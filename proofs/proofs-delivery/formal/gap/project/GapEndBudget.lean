import GapEndRates

/-! Explicit resource bounds at the requested variable precision.
The square root of log(log n) is a public radius for the endpoint promise. -/
namespace Paper01.GapEndBudget
open GapEndRates
noncomputable section

theorem parametric (n : ℕ) (x d : ℝ) (hx : 200000 ≤ x) (hy : 1 ≤ Real.log x)
    (hd : 1 ≤ d) (hd' : d ≤ Real.sqrt (Real.log x)) :
    (2*(phases x d):ℝ) ≤ 6002*d*x/Real.log x ∧
    (↑((phases x d)*(2*n*pool x+2*n*block x)):ℝ) ≤
      80000*(n:ℝ)*d*x^2*Real.sqrt x := by
  obtain ⟨_,_,_,_,_,_,hb,hp⟩ := finite x d hx hy hd hd'
  constructor
  · calc 2*(phases x d:ℝ) ≤ 2*(3001*d*x/Real.log x) := by linarith only [hb]
         _ = _ := by ring
  · push_cast
    have cost := mul_le_mul_of_nonneg_left hp (show 0≤2*(n:ℝ) by positivity)
    nlinarith only [cost]

theorem rates (n : ℕ) (x : ℝ) (hx : 200000 ≤ x) (hy : 1 ≤ Real.log x) :
    let d := Real.sqrt (Real.log x)
    (2*(phases x d):ℝ) ≤ 6002*x/Real.sqrt (Real.log x) ∧
    (↑((phases x d)*(2*n*pool x+2*n*block x)):ℝ) ≤
      80000*(n:ℝ)*x^2*Real.sqrt x*Real.sqrt (Real.log x) ∧
    (↑((phases x d)*(2*n*pool x+2*n*block x)):ℝ) ≤ 80000*(n:ℝ)*x^3 := by
  let d := Real.sqrt (Real.log x)
  have xp : 0 < x := by linarith
  have yp : 0 < Real.log x := by linarith
  have yd : d*d = Real.log x := by
    rw [← sq]
    exact Real.sq_sqrt yp.le
  have dp : 0 < d := Real.sqrt_pos.2 yp
  have d1 : 1≤d := by
    dsimp [d]
    exact Real.one_le_sqrt.mpr hy
  have xy : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos xp]
  have ds : d ≤ Real.sqrt x := Real.sqrt_le_sqrt xy
  obtain ⟨_,_,_,_,_,_,batches,paid⟩ := finite x d hx hy d1 le_rfl
  have rd : 3001*d*x/Real.log x = 3001*x/d := by
    rw [← yd]
    field_simp
  have batch : (2*(phases x d):ℝ) ≤ 6002*x/d := by
    rw [rd] at batches
    have aux := (le_div_iff₀ dp).1 batches
    apply (le_div_iff₀ dp).2
    linarith only [aux]
  have count : (↑((phases x d)*(2*n*pool x+2*n*block x)):ℝ) ≤
      80000*(n:ℝ)*x^2*Real.sqrt x*d := by
    push_cast
    have bound := mul_le_mul_of_nonneg_left paid (show 0≤2*(n:ℝ) by positivity)
    nlinarith only [bound]
  refine ⟨batch,count,count.trans ?_⟩
  have root := mul_le_mul_of_nonneg_left ds (Real.sqrt_nonneg x)
  rw [← sq, Real.sq_sqrt xp.le] at root
  nlinarith only [mul_le_mul_of_nonneg_left root (show 0≤80000*(n:ℝ)*x^2 by positivity)]

#print axioms parametric
#print axioms rates
end
end Paper01.GapEndBudget
