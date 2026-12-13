import RatioOnline

namespace Review.Manuscript.Direct
open Batch2 PaperOnline Real Finset Paper01.Upper.IntervalSolver Complexity
open scoped Classical
noncomputable section
variable {n T : ℕ} [NeZero n] [NeZero T] {s : ℝ}

def joint (A₀ : Fin n → Fin n → ℝ) (s : ℝ) (b : State (Fin n) (Fin n)) : Prop :=
  fullGap A₀ b.row b.col ≤ s ∧
  |Paper01.Upper.IntervalSolver.midpoint b - gameValue A₀| ≤ s/2

def pass (A₀ : Fin n → Fin n → ℝ) (s : ℝ) (b : State (Fin n) (Fin n)) : ℝ :=
  if joint A₀ s b then 1 else 0

/-- Pointwise Markov step. Success concerns the original input A₀,
    while the width comes from the two lists on the grid A. -/
theorem markov
    {A A₀ : Fin n → Fin n → ℝ} {δ : ℝ}
    (ha : ∀ i j, A i j ≤ A₀ i j ∧ A₀ i j ≤ A i j + δ) (hd : 2*δ ≤ s/2)
    (r c : Fin T → Fin n) :
    s/2 ≤ s/2 * pass A₀ s (cert A r c) + width (cert A r c) := by
  have hn := cert_nonneg A r c
  unfold pass
  split
  · linarith
  · rename_i h
    by_contra! e
    exact h (Batch2.transfer (cert_sound A r c) ha (by linarith))

theorem small (hs : 0<s) (hu : s<1)
    (he : T = duration n s) (ht : T < n) :
    2000 * PaperOnline.scale n T ≤ T * (s/8) := by
  subst T
  let T := duration n s
  have pt : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨_,_,b,_⟩ := comparison n hs hu ht
  have q : (16000:ℝ)^2*(1+log ((n:ℝ)/T)) ≤ T*s^2 := by
    apply le_trans _ (time_ge n hs)
    change 1+log ((n:ℝ)/T) ≤ _ at b
    linarith [Real.log_nonneg (show 1 ≤ 1+(n:ℝ)*s^2 by linarith [show 0 ≤ (n:ℝ)*s^2 by positivity])]
  have z : resolution n T ≤ s*T/16000 := by
    rw [resolution,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by norm_num : 0 < (16000:ℝ)^2)]
    linarith only [mul_le_mul_of_nonneg_left q pt.le]
  rw [PaperOnline.scale_eq _ _ (NeZero.pos _) (NeZero.pos _)]
  change 2000 * resolution n T ≤ T * (s/8)
  linarith only [z]

/-- New direct proof of the success bound in the nontrivial regime.
    Any rounding error at most s/4 is allowed. Every policy in the
    conclusion precedes the board, the tape and the input. -/
theorem direct_success (hs : 0<s) (hu : s<1)
    (he : T = duration n s) (ht : T < n) :
    ∃ p : Policy (Fin n) T, ∀ A : Fin n → Fin n → ℝ,
      (∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ), Prob μ →
      ∀ r c : Ω → Fin T → Fin n, Law μ A p r c →
      ∀ (A₀ : Fin n → Fin n → ℝ) (δ : ℝ),
      (∀ i j, A i j ≤ A₀ i j ∧ A₀ i j ≤ A i j + δ) → 2*δ ≤ s/2 →
      3/4 ≤ E μ (fun w => pass A₀ s (cert A (r w) (c w))) := by
  have pt : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨p,hp⟩ := direct (I:=Fin n) (T:=T) (by simpa using ht.le)
  refine ⟨p,?_⟩
  intro A ha Ω _ μ hm r c law A₀ δ h₀ hd
  have h := hp A ha μ hm r c law
  rw [Fintype.card_fin] at h
  have hw := le_of_mul_le_mul_left (h.trans (small hs hu he ht)) pt
  have q := E_mono hm (fun w => markov h₀ hd (r w) (c w))
  rw [E_const hm,E_add,E_mul] at q
  apply le_of_mul_le_mul_left _ hs
  linarith only [hw,q]

#print axioms direct_success
end
end Review.Manuscript.Direct