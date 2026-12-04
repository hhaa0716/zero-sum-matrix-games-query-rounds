import GapScalarScale
import CertLowerMixture
import GapScalarMoment

namespace Paper01.GapScalarTest
open Finset GapScalarScale GapScalarMoment CertLowerMixture
open scoped Classical
noncomputable section
variable {N m : ℕ}
abbrev Bits (N m : ℕ) := (Fin N × Fin m) → Bool

def mixture (d : ℝ) (z : Bits N m) : ℝ :=
  (∑ i : Fin N, planted (row i) d z)/(N : ℝ)

theorem nonneg {d : ℝ} (hd : 0 ≤ d) (dt : d ≤ 1/2) (z : Bits N m) : 0 ≤ mixture d z :=
  div_nonneg (sum_nonneg fun _ _ => planted_nonneg _ hd dt _) (by positivity)

theorem mass (hN : 0 < (N:ℝ)) (d : ℝ) : ∑ z : Bits N m, mixture d z = 1 := by
  classical
  unfold mixture
  rw [← sum_div,sum_comm]
  simp [planted_sum,ne_of_gt hN]

theorem mix_test (hN : 0 < (N:ℝ)) (d : ℝ) (g : Bits N m → ℝ) :
    (∑ z, mixture d z * g z) * (N:ℝ) = ∑ i : Fin N, ∑ z, planted (row i) d z * g z := by
  unfold mixture
  rw [sum_mul,Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (i : Fin N) (z : Bits N m) =>
    planted (row i) d z*g z)]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul]
  field_simp

theorem contrast (hN : 65536 ≤ (N:ℝ)) {d : ℝ} (hd : 0 < d) (dt : d ≤ 1/2)
    (M : Finset (Fin N × Fin m)) (g : Bits N m → ℝ)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (depends : ∀ z w, (∀ a ∈ M,z a=w a) → g z=g w) :
    ∑ z, mixture d z*g z ≤ ∑ z, fair z*g z +
      (1/((N:ℝ)*(Real.log N/(8*d^2))))*(M.card:ℝ) + 1/16 := by
  let t := Real.log (N:ℝ)/(8*d^2)
  have npos : 0 < (N:ℝ) := by linarith
  have logpos : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  have tp : 0 < t := div_pos logpos (by positivity)
  let s := light M t
  let L := fun i : Fin N => like (M ∩ row i) d
  have hsecond (i : Fin N) (hi : i ∈ s) : avg fair (fun z => (L i z)^2) ≤ Real.sqrt N := by
    unfold avg L
    rw [like_second]
    exact GapScalarScale.moment d hd npos _ (by simpa [s,light,t] using hi)
  have horth (i : Fin N) (_hi : i ∈ s) (j : Fin N) (_hj : j ∈ s) (hne : i ≠ j) :
      avg fair (fun z => L i z*L j z) = 1 :=
    like_pair _ _ ((GapScalarScale.disjoint hne).mono inter_subset_right inter_subset_right) d
  have a := raw fair g L s (Real.sqrt N) fair_nonneg fair_sum (fun z => (hg z).1)
    (fun z => (hg z).2) (fun i z => like_nonneg _ hd.le dt z) (fun _ => like_mean _ _)
    hsecond horth
  have same (i : Fin N) : avg fair (fun z => L i z*g z) = ∑ z, planted (row i) d z*g z := by
    rw [projection M (row i) d g depends]
    exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  simp only [same,Finset.sum_sub_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mix_test npos d g] at a
  have hS := heavy M tp
  have hR := small_sqrt hN s
  have hdiff : ((∑ z, mixture d z*g z) - ∑ z, fair z*g z) * (N:ℝ) ≤ (M.card:ℝ)/t + N/16 := by
    change (∑ z, mixture d z*g z)*(N:ℝ) - N*(∑ z, fair z*g z) ≤ _ at a
    change (sᶜ.card:ℝ) ≤ _ at hS
    linarith
  have res := (le_div_iff₀ npos).2 hdiff
  have eq : ((M.card:ℝ)/t + (N:ℝ)/16)/(N:ℝ) =
      (1/((N:ℝ)*t))*(M.card:ℝ) + 1/16 := by
    field_simp
  rw [eq] at res
  change ∑ z, mixture d z*g z ≤ (∑ z, fair z*g z) + (1/((N:ℝ)*t))*M.card + 1/16
  linarith

#print axioms contrast
end
end Paper01.GapScalarTest

