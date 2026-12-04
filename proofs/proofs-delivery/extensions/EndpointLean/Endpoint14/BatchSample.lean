import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! One sampling round in I.14. The whole list of uniform samples can be drawn
in advance. Its interpretation may nevertheless depend on all preceding slots.
Both probabilities below are finite averages over these actual sample lists. -/
namespace Endpoint14.BatchSample

open scoped BigOperators

variable {A S : Type*} [Fintype A]

/-- Exact expectation for a word of independent uniform draws with replacement. -/
noncomputable def tapeMean (b : ℕ) (f : List A → ℝ) : ℝ :=
  match b with
  | 0 => f []
  | b+1 => (∑ a : A, tapeMean b (fun w => f (a :: w))) / Fintype.card A

private theorem tapeMean_zero (b : ℕ) :
    tapeMean b (fun _ : List A => (0 : ℝ)) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [tapeMean, ih]

/-- An independent product sampler for the round can choose the entire word
at once. In particular averaging an indicator is its exact uniform probability. -/
theorem tapeMean_eq_uniform [Nonempty A] (b : ℕ) (f : List A → ℝ) :
    (Fintype.card A : ℝ)^b * tapeMean b f = ∑ w : Fin b → A, f (List.ofFn w) := by
  classical
  have D : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction b generalizing f with
  | zero => simp [tapeMean]
  | succ b ih =>
    let e := Fin.consEquiv (fun _ : Fin (b+1) => A)
    calc
      _ = (Fintype.card A : ℝ)^b * ∑ a : A, tapeMean b (fun w => f (a :: w)) := by
        rw [tapeMean, pow_succ]; field_simp
      _ = ∑ a : A, ∑ w : Fin b → A, f (a :: List.ofFn w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => ih (fun w => f (a :: w)))
      _ = _ := by
        simpa [e, Fintype.sum_prod_type, Fin.consEquiv, List.ofFn_cons] using
          e.sum_comp (fun w => f (List.ofFn w))

variable [DecidableEq A]

/-- A zero-one payoff. The state may contain the entire observed prefix.
An inactive state signifies that contraction or termination has already occurred. -/
def bad (active : S → Bool) (next : S → A → S) (fresh : S → Finset A) (g : ℕ) :
    List A → S → ℕ → ℝ
  | [], s, k => if active s = true ∧ k < g then 1 else 0
  | a :: w, s, k =>
      if active s then bad active next fresh g w (next s a) (if a ∈ fresh s then k+1 else k)
      else 0

private theorem weight_sum (f : Finset A) :
    (∑ a : A, if a ∈ f then (1/2 : ℝ) else 1) =
      (Fintype.card A : ℝ) - f.card / 2 := by
  classical
  calc
    _ = ∑ a : A, (1 - (if a ∈ f then (1/2 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ∈ f <;> norm_num [h]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [Finset.sum_ite_mem]; ring

/-- A geometric lower-tail estimate derived by induction over independent tape
slots. Only a pointwise cardinality inequality for the fresh choices is used. -/
theorem weighted_tail [Nonempty A] (active : S → Bool) (next : S → A → S)
    (fresh : S → Finset A) (ρ : ℝ) (hρ : ρ ≤ 1)
    (fraction : ∀ s, active s = true → ρ * Fintype.card A ≤ (fresh s).card)
    (g b : ℕ) (s : S) (k : ℕ) :
    (2:ℝ)^k * tapeMean b (fun w => bad active next fresh g w s k) ≤
      2^g * (1-ρ/2)^b := by
  classical
  have hq : 0 ≤ 1-ρ/2 := by linarith
  have dpos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  induction b generalizing s k with
  | zero =>
    simp only [tapeMean, bad, pow_zero, mul_one]
    split
    · rename_i h
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.2.le)
    · simp only [mul_zero]; positivity
  | succ b ih =>
    by_cases hs : active s = true
    · let u := fun a : A => tapeMean b (fun w =>
        bad active next fresh g w (next s a) (if a ∈ fresh s then k+1 else k))
      let B : ℝ := 2^g * (1-ρ/2)^b
      have Bnon : 0 ≤ B := by dsimp [B]; positivity
      have each (a : A) : (2:ℝ)^k * u a ≤
          B * (if a ∈ fresh s then (1/2:ℝ) else 1) := by
        by_cases h : a ∈ fresh s
        · have e := ih (next s a) (k+1)
          rw [pow_succ] at e
          simp only [u, h, if_true, B]
          linarith
        · simpa [u, h, B] using ih (next s a) k
      have total := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset A)) => each a)
      rw [← Finset.mul_sum, ← Finset.mul_sum, weight_sum] at total
      have shrink : (Fintype.card A : ℝ) - (fresh s).card / 2 ≤
          (1-ρ/2)*Fintype.card A := by nlinarith [fraction s hs]
      have est := total.trans (mul_le_mul_of_nonneg_left shrink Bnon)
      simp only [tapeMean, bad, hs, if_true]
      rw [← mul_div_assoc, div_le_iff₀ dpos, pow_succ]
      simpa only [u, B, mul_assoc] using est
    · simp [tapeMean, bad, hs, tapeMean_zero]
      positivity

/-- Under the constants used in the two sampling passes the exceptional
probability is exponentially small. The parameter x can be the log of
the dimension in the cover pass or the discovery target in the group pass. -/
theorem exp_tail [Nonempty A] (active : S → Bool) (next : S → A → S)
    (fresh : S → Finset A) (ρ x : ℝ) (hρ : ρ ≤ 1)
    (fraction : ∀ s, active s = true → ρ * Fintype.card A ≤ (fresh s).card)
    (g b : ℕ) (size : (g:ℝ) + 2*x ≤ b*ρ/2) (s : S) :
    tapeMean b (fun w => bad active next fresh g w s 0) ≤ Real.exp (-2*x) := by
  have geometric := weighted_tail active next fresh ρ hρ fraction g b s 0
  simp only [pow_zero, one_mul] at geometric
  have qpos : 0 ≤ 1-ρ/2 := by linarith
  have qexp : 1-ρ/2 ≤ Real.exp (-ρ/2) := by linarith [Real.add_one_le_exp (-ρ/2)]
  have twoexp : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply geometric.trans
  calc
    _ ≤ (Real.exp 1)^g * (Real.exp (-ρ/2))^b :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) twoexp g)
        (pow_le_pow_left₀ qpos qexp b) (pow_nonneg qpos _) (by positivity)
    _ = Real.exp ((g:ℝ) * 1 + b * (-ρ/2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Replay every pre-sampled slot, counting membership in the then-current
residual set. This definition continues to replay after a contraction. -/
def replay (live : S → Finset A) (next : S → A → S) :
    List A → S → ℕ → S × ℕ
  | [], s, k => (s, k)
  | a :: w, s, k => replay live next w (next s a) (if a ∈ live s then k+1 else k)

omit [Fintype A] in
private theorem replay_subset (live : S → Finset A) (next : S → A → S)
    (mono : ∀ s a, live (next s a) ⊆ live s) (w : List A) (s : S) (k : ℕ) :
    live (replay live next w s k).1 ⊆ live s := by
  induction w generalizing s k with
  | nil => exact Finset.Subset.rfl
  | cons a w ih => exact (ih (next s a) _).trans (mono s a)

private noncomputable def uncontracted (ρ : ℝ) (live : S → Finset A) (s : S) : Bool :=
  decide (ρ * Fintype.card A < (live s).card)

private theorem replay_event (live : S → Finset A) (next : S → A → S)
    (mono : ∀ s a, live (next s a) ⊆ live s) (ρ : ℝ) (g : ℕ)
    (w : List A) (s : S) (k : ℕ) :
    bad (uncontracted ρ live) next live g w s k =
      if ρ * Fintype.card A < (live (replay live next w s k).1).card ∧
          (replay live next w s k).2 < g then 1 else 0 := by
  induction w generalizing s k with
  | nil =>
    by_cases h : ρ * Fintype.card A < (live s).card ∧ k < g
    · simp [bad, replay, uncontracted, h.1, h.2]
    · simp [bad, replay, uncontracted, h]
  | cons a w ih =>
    by_cases h : ρ * Fintype.card A < (live s).card
    · have on : uncontracted ρ live s = true := by simpa [uncontracted] using h
      simp only [bad, replay, if_pos on]
      rw [ih]
      split_ifs <;> rfl
    · have hs := Finset.card_le_card (replay_subset live next mono (a::w) s k)
      have shrink : ¬ ρ * Fintype.card A < (live (replay live next (a::w) s k).1).card := by
        have cast : ((live (replay live next (a::w) s k).1).card:ℝ) ≤ (live s).card := by
          exact_mod_cast hs
        linarith
      simp [bad, uncontracted, h, shrink]

/-- The round either contracts the remaining population or accumulates g
discoveries, except on this explicit set of independent tapes. The only
assumption on the deterministic state update is nesting of the actual
residual subsets. No independence is assumed of the successive discoveries. -/
theorem round_failure [Nonempty A] (live : S → Finset A) (next : S → A → S)
    (mono : ∀ s a, live (next s a) ⊆ live s) (ρ x : ℝ) (hρ : ρ ≤ 1)
    (g b : ℕ) (size : (g:ℝ) + 2*x ≤ b*ρ/2) (s : S) :
    tapeMean b (fun w =>
      if ρ * Fintype.card A < (live (replay live next w s 0).1).card ∧
          (replay live next w s 0).2 < g then 1 else 0) ≤ Real.exp (-2*x) := by
  have frac (u : S) (hu : uncontracted ρ live u = true) :
      ρ * Fintype.card A ≤ (live u).card := by
    simp only [uncontracted, decide_eq_true_eq] at hu
    exact hu.le
  simpa only [replay_event live next mono] using
    exp_tail (uncontracted ρ live) next live ρ x hρ frac g b size s

variable {W : Type*} [DecidableEq W]

/-- In a critical group every column has one external positive endpoint.
Several columns may have the same endpoint. -/
def groupLive (tag : A → W) (seen : Finset W) : Finset A :=
  Finset.univ.filter (fun a => tag a ∉ seen)

omit [DecidableEq A] in
private theorem group_subset (tag : A → W) (seen : Finset W) (a : A) :
    groupLive tag (insert (tag a) seen) ⊆ groupLive tag seen := by
  intro c hc
  simp only [groupLive, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact fun h => hc (Finset.mem_insert_of_mem h)

/-- The counter in the replay really counts distinct new external endpoints. -/
theorem group_counts_distinct (tag : A → W) (w : List A) (seen : Finset W) (k : ℕ) :
    let r := replay (groupLive tag) (fun h a => insert (tag a) h) w seen k
    r.1.card + k = seen.card + r.2 := by
  induction w generalizing seen k with
  | nil => rfl
  | cons a w ih =>
    let s' := insert (tag a) seen
    let k' := if a ∈ groupLive tag seen then k+1 else k
    let r := replay (groupLive tag) (fun h c => insert (tag c) h) w s' k'
    change r.1.card + k = seen.card + r.2
    have acc : r.1.card + k' = s'.card + r.2 := ih s' k'
    have step : s'.card + k = seen.card + k' := by
      by_cases h : tag a ∈ seen
      · simp [s', k', groupLive, h]
      · simp [s', k', groupLive, h, Finset.card_insert_of_notMem]; omega
    omega

/-- Group pass with repeated sampling, expressed solely via the number of
columns still unseen and the cardinality of the observed endpoint set. -/
theorem group_failure [Nonempty A] (tag : A → W) (ρ x : ℝ) (hρ : ρ ≤ 1)
    (g b : ℕ) (size : (g:ℝ) + 2*x ≤ b*ρ/2) (seen : Finset W) :
    tapeMean b (fun w =>
      let r := replay (groupLive tag) (fun h a => insert (tag a) h) w seen 0
      if ρ * Fintype.card A < (groupLive tag r.1).card ∧ r.1.card < seen.card + g
      then 1 else 0) ≤ Real.exp (-2*x) := by
  let next := fun (h : Finset W) (a : A) => insert (tag a) h
  have he (w : List A) :
      (replay (groupLive tag) next w seen 0).2 < g ↔
        (replay (groupLive tag) next w seen 0).1.card < seen.card + g := by
    have h := group_counts_distinct tag w seen 0
    change (replay (groupLive tag) next w seen 0).1.card + 0 =
      seen.card + (replay (groupLive tag) next w seen 0).2 at h
    omega
  simpa only [he] using
    round_failure (groupLive tag) next (group_subset tag) ρ x hρ g b size seen

/-- In the cover pass a state consists of the union of the selected disjoint
positive supports. An empty positive support terminates the construction. -/
def coverLive (pos : A → Finset W) : Option (Finset W) → Finset A
  | none => ∅
  | some h => Finset.univ.filter (fun a => Disjoint (pos a) h)

def coverNext (pos : A → Finset W) : Option (Finset W) → A → Option (Finset W)
  | none, _ => none
  | some h, a =>
    if Disjoint (pos a) h then
      if pos a = ∅ then none else some (h ∪ pos a)
    else some h

omit [DecidableEq A] in
private theorem cover_subset (pos : A → Finset W) (h : Option (Finset W)) (a : A) :
    coverLive pos (coverNext pos h a) ⊆ coverLive pos h := by
  cases h with
  | none => simp [coverNext, coverLive]
  | some h =>
    by_cases hd : Disjoint (pos a) h
    · by_cases he : pos a = ∅
      · simp [coverNext, he, coverLive]
      · intro c hc
        simp only [coverNext, hd, if_true, he, if_false, coverLive,
          Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.mono_right Finset.subset_union_left
    · simp [coverNext, hd]

/-- Cover pass: failure means that the uncovered population stays large and
fewer than g disjoint sets were accepted. An encountered empty support yields
an empty residual population, as required for termination. -/
theorem cover_failure [Nonempty A] (pos : A → Finset W) (ρ x : ℝ) (hρ : ρ ≤ 1)
    (g b : ℕ) (size : (g:ℝ) + 2*x ≤ b*ρ/2) (h : Finset W) :
    tapeMean b (fun w =>
      let r := replay (coverLive pos) (coverNext pos) w (some h) 0
      if ρ * Fintype.card A < (coverLive pos r.1).card ∧ r.2 < g
      then 1 else 0) ≤ Real.exp (-2*x) :=
  round_failure _ _ (cover_subset pos) ρ x hρ g b size (some h)

/-- Both numerical choices of the relative contraction factor in I.14
satisfy the size requirement of the one-round theorem. -/
theorem cover_size (b g : ℕ) (hb : 0 < b) (x : ℝ) (hx : 0 ≤ x) :
    (g:ℝ) + 2*x ≤ b*(8*((g:ℝ)+x)/b)/2 := by
  have B : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (b:ℝ)*(8*((g:ℝ)+x)/b)/2 = 4*(g+x) := by field_simp; ring
  rw [e]
  linarith [Nat.cast_nonneg (α := ℝ) g]

theorem group_size (b g : ℕ) (hb : 0 < b) :
    (g:ℝ) + 2*g ≤ b*(8*(g:ℝ)/b)/2 := by
  have B : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (b:ℝ)*(8*(g:ℝ)/b)/2 = 4*g := by field_simp; ring
  rw [e]
  linarith [Nat.cast_nonneg (α := ℝ) g]

end Endpoint14.BatchSample
