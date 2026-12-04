import GapNoiseCoupled

/-! Probability of a cover failure somewhere in an adaptive two-batch
execution. The first pool at an edge can depend on the entire current
history and its two covering events need not be independent. -/

namespace Paper01.GapThresholdCoverTree
noncomputable section
open Finset GapNoiseTree GapNoiseJoint

variable {κ σ α β : Type*} [Fintype κ] [Fintype σ] [Fintype α] [Fintype β]

def allGood (C : List κ → κ → Prop) : List κ → Prop
  | [] => True
  | a::h => allGood C h ∧ C h a

/-- Indicator that a required cover is missing. -/
def miss (c : Prop) : ℝ := @ite ℝ c (Classical.propDecidable _) 0 1

theorem miss_and_le (A B : Prop) : miss (A ∧ B) ≤ miss A + miss B := by
  classical
  by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb,miss]

theorem miss_nonneg (A : Prop) : 0 ≤ miss A := by
  classical
  by_cases ha : A <;> simp [ha,miss]

theorem miss_all {τ : Type*} [Fintype τ] (C : τ → Prop) :
    miss (∀ i, C i) ≤ ∑ i, miss (C i) := by
  classical
  by_cases hg : ∀ i, C i
  · simp [hg,miss]
  · obtain ⟨i, hi⟩ := not_forall.mp hg
    have e := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset τ)) => miss_nonneg (C j))
      (Finset.mem_univ i)
    simpa only [miss, if_neg hg, if_neg hi] using e

theorem continuation (P : Kernel κ) (C : List κ → κ → Prop) (δ : ℝ)
    (oneStep : ∀ h, ∑ a, P.w h a * miss (C h a) ≤ δ)
    (t : ℕ) (h : List κ) :
    mean P (fun p => miss (allGood C p)) t h ≤ miss (allGood C h) + (t : ℝ)*δ := by
  induction t generalizing h with
  | zero => simp [mean]
  | succ t ih =>
    calc
      _ ≤ ∑ a, P.w h a * (miss (allGood C h) + miss (C h a) + (t : ℝ)*δ) := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (P.nonneg h a)
        exact (ih (a::h)).trans (add_le_add (miss_and_le _ _) le_rfl)
      _ = miss (allGood C h) + (∑ a, P.w h a * miss (C h a)) + (t : ℝ)*δ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
      _ ≤ _ := by rw [Nat.cast_succ]; linarith [oneStep h]

/-- Union bound over all stages, with success evaluated on complete leaves. -/
theorem failure (P : Kernel κ) (C : List κ → κ → Prop) (δ : ℝ)
    (oneStep : ∀ h, ∑ a, P.w h a * miss (C h a) ≤ δ) (T : ℕ) :
    mean P (fun h => miss (allGood C h)) T [] ≤ (T : ℝ)*δ := by
  simpa [allGood, miss] using continuation P C δ oneStep T []

/-- First-failure version: no one-step hypothesis is needed beyond an
already failed history. -/
theorem failure_on_good (P : Kernel κ) (C : List κ → κ → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (oneStep : ∀ h, allGood C h → ∑ a, P.w h a * miss (C h a) ≤ δ) (T : ℕ) :
    mean P (fun h => miss (allGood C h)) T [] ≤ (T : ℝ)*δ := by
  classical
  let Q : List κ → κ → Prop := fun h a => allGood C h → C h a
  have eq (h : List κ) : allGood Q h ↔ allGood C h := by
    induction h with
    | nil => exact Iff.rfl
    | cons a h ih => simp only [allGood, ih, Q]; tauto
  have b (h : List κ) : ∑ a, P.w h a * miss (Q h a) ≤ δ := by
    by_cases ch : allGood C h
    · simpa only [Q, ch, true_implies] using oneStep h ch
    · simpa [Q,ch,miss] using hδ
  simpa only [eq] using failure P Q δ b T

/-- Later empirical samples integrate out exactly for every real function
of the first batch. -/
theorem first_marginal (L : Law σ α β) (k : ℕ) (f : σ → ℝ) :
    ∑ r : Record k σ α β, weight L r * f r.1 = ∑ s, L.first s * f s := by
  have h := factor L (fun s (_ : Fin k → α) => f s) (fun _ _ => 1)
  simpa only [mul_one, GapNoiseEmpirical.mass _ (L.col_total _) k, ← Finset.sum_mul,
    GapNoiseEmpirical.mass _ (L.row_total _) k, one_mul] using h

theorem two_first (L : Law σ α β) (R C : σ → Prop) (δR δC : ℝ)
    (hr : ∑ s, L.first s * miss (R s) ≤ δR) (hc : ∑ s, L.first s * miss (C s) ≤ δC) :
    ∑ s, L.first s * miss (R s ∧ C s) ≤ δR+δC := by
  calc
    _ ≤ ∑ s, L.first s * (miss (R s) + miss (C s)) :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (miss_and_le _ _) (L.first_nonneg s))
    _ ≤ _ := by simp only [mul_add, Finset.sum_add_distrib]; exact add_le_add hr hc

/-- Combine the separate estimates for every truncation scale on one side. -/
theorem first_scales {τ : Type*} [Fintype τ] (L : Law σ α β)
    (C : τ → σ → Prop) (δ : τ → ℝ)
    (hb : ∀ i, ∑ s, L.first s * miss (C i s) ≤ δ i) :
    ∑ s, L.first s * miss (∀ i, C i s) ≤ ∑ i, δ i := by
  calc
    _ ≤ ∑ s, L.first s * (∑ i, miss (C i s)) :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (miss_all _) (L.first_nonneg s))
    _ = ∑ i, ∑ s, L.first s * miss (C i s) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := sum_le_sum (fun i _ => hb i)

/-- Two first-pool covers at every history, on the very same leaf law as
the posterior-noise estimates. -/
theorem first_covers {k : ℕ} (laws : List (Record k σ α β) → Law σ α β)
    (R C : List (Record k σ α β) → σ → Prop) (δR δC : ℝ)
    (hr : ∀ h, ∑ s, (laws h).first s * miss (R h s) ≤ δR)
    (hc : ∀ h, ∑ s, (laws h).first s * miss (C h s) ≤ δC) (T : ℕ) :
    mean (kernel k laws) (fun h => miss (allGood (fun p a => R p a.1 ∧ C p a.1) h))
      T [] ≤ (T : ℝ)*(δR+δC) := by
  apply failure
  intro h
  exact (first_marginal (laws h) k (fun s => miss (R h s ∧ C h s))).le.trans
    (two_first (laws h) (R h) (C h) δR δC (hr h) (hc h))

/-- A terminal noise bound can be combined with a cover bound for the
same tree without any conditional independence assumption. -/
theorem with_terminal_event (P : Kernel κ) (C : List κ → κ → Prop)
    (G : List κ → Prop) (T : ℕ) (d u : ℝ)
    (cover : mean P (fun h => miss (allGood C h)) T [] ≤ d)
    (noise : mean P (fun h => miss (G h)) T [] ≤ u) :
    mean P (fun h => miss (allGood C h ∧ G h)) T [] ≤ d+u := by
  calc
    _ ≤ mean P (fun h => miss (allGood C h) + miss (G h)) T [] :=
      mean_mono_length _ _ _ _ _ (fun _ _ => miss_and_le _ _)
    _ ≤ _ := (GapNoiseCoupled.mean_add P _ _ T []).le.trans (add_le_add cover noise)

#print axioms failure
#print axioms first_covers
end
end Paper01.GapThresholdCoverTree
