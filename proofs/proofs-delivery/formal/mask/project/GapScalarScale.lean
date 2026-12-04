import Mathlib

/-! Counting and quantitative cutoffs for a single nonadaptive observation. -/
namespace Paper01.GapScalarScale
open Finset
open scoped Classical
noncomputable section

variable {N m : ℕ}

def row (i : Fin N) : Finset (Fin N × Fin m) :=
  univ.filter (fun a => a.1=i)

theorem disjoint {i j : Fin N} (hne : i ≠ j) :
    Disjoint (row (m:=m) i) (row j) := by
  apply Finset.disjoint_left.mpr
  intro a hi hj
  simp [row] at hi hj
  exact hne (hi.symm.trans hj)

theorem partition (M : Finset (Fin N × Fin m)) :
    ∑ i : Fin N, (M ∩ row i).card = M.card := by
  classical
  have eq (i : Fin N) : M ∩ row i = M.filter (fun a => a.1=i) := by
    ext a; simp [row]
  simp_rw [eq]
  simpa using sum_card_fiberwise_eq_card_filter M univ Prod.fst

def light (M : Finset (Fin N × Fin m)) (t : ℝ) : Finset (Fin N) :=
  univ.filter (fun i => ((M ∩ row i).card : ℝ) ≤ t)

theorem heavy (M : Finset (Fin N × Fin m)) {t : ℝ} (ht : 0 < t) :
    ((light M t)ᶜ.card : ℝ) ≤ (M.card : ℝ)/t := by
  apply (le_div_iff₀ ht).2
  calc
    _ = ∑ _i ∈ (light M t)ᶜ, t := by simp
    _ ≤ ∑ i ∈ (light M t)ᶜ, ((M ∩ row i).card : ℝ) := by
      refine sum_le_sum (fun i hi => ?_)
      simpa [light] using (le_of_lt (show t < ((M ∩ row i).card : ℝ) by simpa [light] using hi))
    _ ≤ ∑ i : Fin N, ((M ∩ row i).card : ℝ) :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = (M.card : ℝ) := by exact_mod_cast partition M

theorem moment (d : ℝ) (hd : 0 < d) (hN : 0 < (N:ℝ)) (k : ℕ)
    (hk : (k:ℝ) ≤ Real.log N / (8*d^2)) :
    (1+4*d^2)^k ≤ Real.sqrt N := by
  have hx := (le_div_iff₀ (by positivity : 0 < 8*d^2)).1 hk
  have hbase : 1+4*d^2 ≤ Real.exp (4*d^2) := by linarith [Real.add_one_le_exp (4*d^2)]
  calc
    _ ≤ (Real.exp (4*d^2))^k := pow_le_pow_left₀ (by positivity) hbase k
    _ = Real.exp ((k:ℝ)*(4*d^2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log N / 2) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.sqrt N := by rw [Real.exp_half,Real.exp_log hN]

theorem small_sqrt (hN : 65536 ≤ (N:ℝ)) (s : Finset (Fin N)) :
    Real.sqrt ((s.card:ℝ)*Real.sqrt N) ≤ (N:ℝ)/16 := by
  have h0 : 0 ≤ (N:ℝ) := by positivity
  have hsq := Real.sq_sqrt h0
  have hl : (256:ℝ) ≤ Real.sqrt N := by
    nlinarith only [hsq,hN,Real.sqrt_nonneg (N:ℝ),sq_nonneg ((Real.sqrt N)-256)]
  have hk : (s.card:ℝ) ≤ N := by exact_mod_cast (by simpa using s.card_le_univ : s.card ≤ N)
  have hm : 256*Real.sqrt N ≤ (N:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg (N:ℝ)),hsq]
  have hb := mul_le_mul_of_nonneg_left hm h0
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith only [hb,mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg (N:ℝ))]

#print axioms heavy
#print axioms moment
#print axioms small_sqrt
end
end Paper01.GapScalarScale
