import E3Main

namespace RangeProof
open Real Filter Finset Edge2 MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
noncomputable section
universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s Q : ℝ} {R : ℕ}

def Finds (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (s Q : ℝ) : Prop :=
  ∃ R ask out win, Rewards (n:=n) μ s Q R ask out win

omit [IsProbabilityMeasure μ] in
theorem pair [NeZero n] {D : InputClass}
    (h : FirstReadAlgorithm (n:=n) μ D .gap s R Q ∨ FirstReadAlgorithm (n:=n) μ D .both s R Q) :
    Finds n μ s Q := by
  rcases h with h|h
  · exact ⟨R,gapRewards h⟩
  · exact ⟨R,jointRewards h⟩

theorem rewardsAt {x : ℝ} (hs : 0<s) (hsx : s≤x) (hx : x≤1/48)
    (num : Sufficient n x) (h : Finds n μ s Q) : (1/230400)*F n x ≤ Q := by
  obtain ⟨m,d,k,l,p,u,ε,hm,hsz,hd,hk,hu,hp,he,small,hl,scale,numeric,loss⟩ := num
  obtain ⟨R,ask,out,win,run⟩ := h
  exact loss.trans (uniformReward hm hsz hd hk (hs.trans_le hsx) hx hu hp he small hl scale numeric
    (run.mono hsx))

theorem precise :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s≤1/48 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ s Q ∨ Finds n μ s Q) → c*F n s ≤ Q := by
  obtain ⟨c,hc,h⟩ := through_zero
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with k hn
  intro t hs h1 Ω m μ p q hq
  obtain ⟨x,hle,hx,num,l⟩ := hn t hs h1
  apply l.trans
  exact hq.elim (actual hs hle hx num) (rewardsAt hs hle hx num)

theorem coarseSize {s : ℝ} (hs : 1/48 < s) (h : 2305 ≤ log n) :
    F n s ≤ 4608*n*log (log n) := by
  have hs0 : 0 < s := by linarith
  have sl : 1 ≤ 2304*s^2 := by nlinarith
  have b : D n s ≤ 2304*log n := (min_le_right ..).trans (by
    rw [div_le_iff₀ (by positivity : 0<s^2)]
    nlinarith [mul_le_mul_of_nonneg_left sl (show 0 ≤ log n by linarith)])
  have b0 : 0 ≤ D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  have f := Real.log_le_log (show 0<1+D n s by linarith)
    (show 1+D n s ≤ (log n)^2 by nlinarith)
  rw [Real.log_pow] at f
  push_cast at f
  have g : (n:ℝ)/s^2 ≤ 2304*n := by
    rw [div_le_iff₀ (by positivity : 0<s^2)]
    nlinarith [mul_le_mul_of_nonneg_left sl (show (0:ℝ) ≤ n by positivity)]
  exact (mul_le_mul g f (Real.log_nonneg (by linarith)) (by positivity)).trans_eq (by ring)

#print axioms pair
#print axioms precise
#print axioms coarseSize
end
end RangeProof

