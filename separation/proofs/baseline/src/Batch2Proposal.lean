import Batch2Info

/-! A two-proposal rule. Its marginal computation is valid also at support
boundaries. The clipped residual uses a square completion with constant 5. -/
namespace Batch2
open Finset Real
noncomputable section
variable {I : Type} [Fintype I] {p z : I → ℝ}

def clip (x y : ℝ) := max (-(y/4)) (min (y/4) (x-y))
def adj (x y : ℝ) := clip x y / y
def takeFirst (p z : I → ℝ) (i j : I) := (1+adj (z i) (p i)-adj (z j) (p j))/2
def chosen (p z : I → ℝ) (i : I) :=
  p i + clip (z i) (p i) - p i * ∑ j, clip (z j) (p j)
def ordinary (p z : I → ℝ) (i : I) := min (chosen p z i) (z i)
def delayed (p z : I → ℝ) (i : I) := max (z i - chosen p z i) 0
def rate (p z : I → ℝ) := ∑ i, delayed p z i

theorem clip_adj {x y : ℝ} (hy : 0 ≤ y) :
    y * adj x y = clip x y ∧ |adj x y| ≤ 1/4 := by
  rcases hy.eq_or_lt with e | hy
  · subst y
    simp [adj,clip]
  refine ⟨mul_div_cancel₀ _ hy.ne',?_⟩
  rw [adj,abs_le,le_div_iff₀ hy,div_le_iff₀ hy]
  unfold clip
  exact ⟨le_trans (by linarith) (le_max_left _ _),
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩

theorem take_valid (hp : Prob p) (z : I → ℝ) (i j : I) :
    0 ≤ takeFirst p z i j ∧ takeFirst p z i j ≤ 1 := by
  have a := abs_le.mp (clip_adj (x:=z i) (hp.1 i)).2
  have b := abs_le.mp (clip_adj (x:=z j) (hp.1 j)).2
  unfold takeFirst
  constructor <;> linarith

/-- The sum of both labelled paths, including the two ways to select (i,i). -/
theorem two_drafts (hp : Prob p) (z : I → ℝ) (i : I) :
    (∑ j, p i * p j * takeFirst p z i j) +
    (∑ j, p j * p i * (1-takeFirst p z j i)) = chosen p z i := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ j, ((p i + clip (z i) (p i)) * p j - p i * clip (z j) (p j)) := by
      apply sum_congr rfl
      intro j _
      unfold takeFirst
      rw [← (clip_adj (x:=z i) (hp.1 i)).1,← (clip_adj (x:=z j) (hp.1 j)).1]
      ring
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,hp.2,mul_one,chosen]

theorem valid_choices (hp : Prob p) (z : I → ℝ) : Prob (chosen p z) := by
  constructor
  · intro i
    rw [← two_drafts hp]
    exact add_nonneg
      (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp.1 i) (hp.1 j)) (take_valid hp z i j).1)
      (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp.1 j) (hp.1 i))
        (sub_nonneg.mpr (take_valid hp z j i).2))
  · simp only [chosen,sum_sub_distrib,sum_add_distrib,← sum_mul,hp.2]
    ring

theorem flags (hp : Prob p) (hz : Prob z) (i : I) :
    0 ≤ ordinary p z i ∧ 0 ≤ delayed p z i ∧ ordinary p z i + delayed p z i = z i := by
  unfold ordinary delayed
  refine ⟨le_min ((valid_choices hp z).1 i) (hz.1 i),le_max_right _ _,?_⟩
  rcases le_total (chosen p z i) (z i) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)];ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]

theorem accept (hp : Prob p) (hz : Prob z) (i : I) :
    let q := chosen p z i
    q * min 1 (z i / q) = ordinary p z i := by
  intro q
  have hn := (valid_choices hp z).1 i
  change q * min 1 (z i / q) = min q (z i)
  rcases hn.eq_or_lt with h | h
  · rw [show q = 0 from h.symm,zero_mul,min_eq_left (hz.1 i)]
  · have hq : 0 < q := h
    rw [mul_min_of_nonneg _ _ hq.le,mul_one,mul_div_cancel₀ _ hq.ne']

theorem residual (hp : Prob p) (hz : Prob z) (i : I) :
    (∑ j, (chosen p z j-ordinary p z j)) * (delayed p z i / rate p z)
      = delayed p z i := by
  have e : ∑ j, (chosen p z j-ordinary p z j) = rate p z := by
    rw [sum_sub_distrib,(valid_choices hp z).2]
    have a := sum_congr (s₁:=univ) rfl (fun j _ => (flags hp hz j).2.2)
    rw [sum_add_distrib,hz.2] at a
    unfold rate;linarith
  rw [e]
  by_cases h : rate p z = 0
  · have hi : delayed p z i ≤ rate p z :=
      single_le_sum (fun j _ => (flags hp hz j).2.1) (mem_univ i)
    rw [h,zero_mul]
    exact le_antisymm (flags hp hz i).2.1 (hi.trans h.le)
  · exact mul_div_cancel₀ _ h

theorem residual_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y=0 → x=0) :
    |x - y - clip x y| ≤ 5 * atom x y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hell hx hy hc) (by norm_num : (0:ℝ) ≤ 5))
  have sx := Real.sq_sqrt hx
  have sy := Real.sq_sqrt hy
  have hi : x - 5*y/4 ≤ 5*(√x - √y)^2 := by
    nlinarith [sq_nonneg (2*√x-5*√y/2)]
  have lo : 3*y/4 - x ≤ 5*(√x - √y)^2 := by
    nlinarith [sq_nonneg (2*√x-3*√y/2),sq_nonneg (√x-√y)]
  unfold clip
  rw [abs_le]
  rcases le_total (x-y) (-(y/4)) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    constructor <;> linarith [sq_nonneg (√x-√y)]
  rw [max_eq_right (le_min (by linarith) h)]
  rcases le_total (y/4) (x-y) with e|e
  · rw [min_eq_left e]
    constructor <;> linarith [sq_nonneg (√x-√y)]
  · rw [min_eq_right e,sub_self]
    constructor <;> linarith [sq_nonneg (√x-√y)]

theorem delay_kl (hp : Prob p) (hz : Prob z) (hc : AC z p) :
    rate p z ≤ 5 * kl z p := by
  let c := ∑ j, clip (z j) (p j)
  let e (i : I) := z i - p i - clip (z i) (p i)
  have ec : ∑ i, e i = -c := by
    simp only [e,c,sum_sub_distrib,hz.2,hp.2,sub_self,zero_sub]
  have hc' : |c| ≤ ∑ i, |e i| := by
    rw [← abs_neg c,← ec];exact abs_sum_le_sum_abs _ _
  have hi (i : I) : 2*delayed p z i ≤ |e i| + p i * |c| + (z i - chosen p z i) := by
    have h0 : z i - chosen p z i = e i + p i * c := by unfold e chosen c;ring
    have hh := abs_add_le (e i) (p i*c)
    rw [abs_mul,abs_of_nonneg (hp.1 i),← h0] at hh
    unfold delayed
    rcases le_total 0 (z i - chosen p z i) with h|h
    · rw [max_eq_left h];linarith [le_abs_self (z i-chosen p z i)]
    · rw [max_eq_right h];linarith [neg_le_abs (z i-chosen p z i)]
  have a := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,sum_sub_distrib,hz.2,
    (valid_choices hp z).2,hp.2] at a
  have b : (∑ i, |e i|) ≤ 5*kl z p := by
    rw [kl,mul_sum]
    exact sum_le_sum (fun i _ => residual_sq (hz.1 i) (hp.1 i) (hc i))
  unfold rate;linarith

theorem continuous_flags (i : I) :
    Continuous (fun v : (I → ℝ) × (I → ℝ) => ordinary v.1 v.2 i) ∧
    Continuous (fun v : (I → ℝ) × (I → ℝ) => delayed v.1 v.2 i) := by
  unfold ordinary delayed chosen clip
  constructor <;> fun_prop

#print axioms two_drafts
#print axioms flags
#print axioms accept
#print axioms residual
#print axioms delay_kl
#print axioms continuous_flags
end
end Batch2

