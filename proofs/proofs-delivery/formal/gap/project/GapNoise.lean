import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Paper01.GapNoise
noncomputable section
open Finset
variable {ι κ : Type*} [Fintype ι]

/-- Finite relative entropy. The theorem requires the posterior to vanish
where the prior does, so no infinite-divergence convention is needed. -/
def divergence (q p : ι → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

def score (q e : ι → ℝ) : ℝ := ∑ i, q i * e i

def moment (p f : ι → ℝ) : ℝ := ∑ i, p i * Real.exp (f i)

def symMoment (p e : ι → ℝ) (l : ℝ) : ℝ :=
  (moment p (fun i => l * e i) + moment p (fun i => -(l * e i))) / 2

theorem moment_pos {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (f : ι → ℝ) : 0 < moment p f := by
  classical
  have hex : ∃ i, 0 < p i := by
    by_contra! h
    have hz : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  obtain ⟨i, hi⟩ := hex
  apply Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le)
  exact ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

theorem symMoment_pos {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (e : ι → ℝ) (l : ℝ) : 0 < symMoment p e l := by
  unfold symMoment
  exact div_pos (add_pos (moment_pos hp hp1 _) (moment_pos hp hp1 _)) (by norm_num)

theorem gibbs {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hs : ∀ i, 0 < q i → 0 < p i) (f : ι → ℝ) :
    score q f ≤ divergence q p + Real.log (moment p f) := by
  let Z := moment p f
  have hZ : 0 < Z := moment_pos hp hp1 f
  let b : ι → ℝ := fun i => p i * Real.exp (f i) / Z
  have hbn : ∀ i, 0 ≤ b i := fun i => div_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) hZ.le
  have hb : ∑ i, b i = 1 := by
    dsimp only [b]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hpoint (i : ι) : q i * f i - q i * Real.log (q i / p i) - q i * Real.log Z
      ≤ b i - q i := by
    by_cases hi : q i = 0
    · simpa [hi] using hbn i
    have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
    have hpi := hs i hqi
    have hbi : 0 < b i := div_pos (mul_pos hpi (Real.exp_pos _)) hZ
    have hlog := Real.log_le_sub_one_of_pos (div_pos hbi hqi)
    have hmp := mul_le_mul_of_nonneg_left hlog hqi.le
    have hcalc : q i * (b i / q i - 1) = b i - q i := by field_simp
    rw [hcalc] at hmp
    rw [Real.log_div hbi.ne' hqi.ne'] at hmp
    have hlogb : Real.log (b i) = Real.log (p i) + f i - Real.log Z := by
      rw [show b i = p i * Real.exp (f i) / Z from rfl,
        Real.log_div (mul_pos hpi (Real.exp_pos _)).ne' hZ.ne',
        Real.log_mul hpi.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlogb] at hmp
    rw [Real.log_div hqi.ne' hpi.ne']
    linarith only [hmp]
  have hsums := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, hb, sub_self] at hsums
  unfold score divergence
  change _ ≤ _ + Real.log Z
  linarith

theorem posterior_edge {p q e : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hs : ∀ i, 0 < q i → 0 < p i) (l : ℝ) :
    l * |score q e| ≤ divergence q p + Real.log 2 + Real.log (symMoment p e l) := by
  let a : ι → ℝ := fun i => l * e i
  let b : ι → ℝ := fun i => -(l * e i)
  have hZ := symMoment_pos hp hp1 e l
  have ha := moment_pos hp hp1 a
  have hb := moment_pos hp hp1 b
  have hmajor (z : ℝ) (hz : 0 < z) (h : z ≤ 2 * symMoment p e l) :
      Real.log z ≤ Real.log 2 + Real.log (symMoment p e l) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hZ.ne']
    exact Real.log_le_log hz h
  by_cases hv : 0 ≤ score q e
  · rw [abs_of_nonneg hv]
    have hv1 : score q a = l * score q e := by
      simp only [score, a, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h := gibbs hp hq hp1 hq1 hs a
    rw [hv1] at h
    have hle : moment p a ≤ 2 * symMoment p e l := by
      change moment p a ≤ 2 * ((moment p a + moment p b) / 2)
      linarith
    linarith [hmajor _ ha hle]
  · rw [abs_of_neg (lt_of_not_ge hv)]
    have hv1 : score q b = -(l * score q e) := by
      simp only [score, b, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h := gibbs hp hq hp1 hq1 hs b
    rw [hv1] at h
    have hle : moment p b ≤ 2 * symMoment p e l := by
      change moment p b ≤ 2 * ((moment p a + moment p b) / 2)
      linarith
    linarith [hmajor _ hb hle]

theorem conditional_moment [Fintype κ] {p : ι → ℝ} {w : κ → ℝ}
    {err : κ → ι → ℝ} {l U : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hplus : ∀ i, ∑ j, w j * Real.exp (l * err j i) ≤ U)
    (hminus : ∀ i, ∑ j, w j * Real.exp (-(l * err j i)) ≤ U) :
    ∑ j, w j * symMoment p (err j) l ≤ U := by
  have reorder (f : κ → ι → ℝ) :
      ∑ j, w j * moment p (f j) = ∑ i, p i * ∑ j, w j * Real.exp (f j i) := by
    simp only [moment, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have each (f : κ → ι → ℝ) (hf : ∀ i, ∑ j, w j * Real.exp (f j i) ≤ U) :
      ∑ j, w j * moment p (f j) ≤ U := by
    rw [reorder]
    calc
      _ ≤ ∑ i, p i * U := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i))
      _ = U := by rw [← Finset.sum_mul, hp1, one_mul]
  simp only [symMoment, mul_div_assoc', mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hp' := each (fun j i => l * err j i) hplus
  have hm' := each (fun j i => -(l * err j i)) hminus
  linarith

end
end Paper01.GapNoise
