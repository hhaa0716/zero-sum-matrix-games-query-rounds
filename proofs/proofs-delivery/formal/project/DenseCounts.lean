import DrawCounts
import StageBudget
import DyadicParameters
import Mathlib.Tactic

/-! Cost of the concrete rounded draw counts in the multigroup dense
algorithm of §5. The empirical net sizes are used analytically; they are
not themselves queried. -/

namespace Paper01.Upper.DenseCounts

open Paper01.DrawCounts Paper01.Upper.StageBudget
open Finset

private theorem round_le {v c m : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) (hv : v ≤ c*m) :
    (⌈v⌉₊ : ℝ) ≤ (c+1)*m := by
  have hp : 0 ≤ c*m := mul_nonneg hc (zero_le_one.trans hm)
  have hceil : (⌈v⌉₊ : ℝ) ≤ ⌈c*m⌉₊ := by exact_mod_cast Nat.ceil_mono hv
  linarith [(Nat.ceil_lt_add_one hp).le]

noncomputable def kCoeff (P : ℝ) : ℝ := 128*P^2+1
noncomputable def cCoeff (P : ℝ) : ℝ := 4096*P*(kCoeff P+2)+1
noncomputable def rCoeff (P V : ℝ) : ℝ := (kCoeff P+1)*V+1
noncomputable def eCoeff (P : ℝ) : ℝ := 2*P^2+1

private theorem grow {x : ℝ} (hx : 1 ≤ x) (i j : ℕ) (hij : i ≤ j) : x^i ≤ x^j :=
  pow_le_pow_right₀ hx hij

/-- Explicit per-step numbers of lines, with a common logarithmic envelope L,
U=n^a, X=1/√e, P=16(H+1), and T≤VX. The input bounds directly concern the
parameters of the sampling rules, not their aggregate cost. -/
theorem step_counts {n T : ℕ} {δ D η ξ X U L P V : ℝ}
    (hx : 1 ≤ X) (hu : 1 ≤ U) (hl : 1 ≤ L) (hp : 0 ≤ P) (hv : 0 ≤ V)
    (hd : 0 < δ) (hdi : δ⁻¹ ≤ P*X^2) (hD0 : 0 ≤ D) (hD : D ≤ 1024*U)
    (heta : 0 ≤ η⁻¹) (hetab : η⁻¹ ≤ U*T) (hT : (T:ℝ) ≤ V*X)
    (ln4 : Real.log (4*(n:ℝ)) ≤ L) (ln2 : Real.log (2*(n:ℝ)) ≤ L)
    (ln3 : Real.log (2*(n:ℝ)+1) ≤ L) (lnn : Real.log (n:ℝ) ≤ L)
    (hn : 1 ≤ n) (lξ : -Real.log ξ ≤ L) :
    let k := netSize n δ
    (columnDraws n k D δ ξ:ℝ) ≤ cCoeff P * (U*X^6*L^2) ∧
    (rowDraws n k η ξ:ℝ) ≤ rCoeff P V * (U*X^5*L^2) ∧
    (empiricalDraws n δ ξ:ℝ) ≤ eCoeff P * (X^4*L) := by
  dsimp only
  have x0 := zero_le_one.trans hx
  have u0 := zero_le_one.trans hu
  have l0 := zero_le_one.trans hl
  have hni : (1:ℝ) ≤ n := by exact_mod_cast hn
  have did : 0 ≤ δ⁻¹ := inv_nonneg.mpr hd.le
  have lnn0 := Real.log_nonneg hni
  have ln30 : 0 ≤ Real.log (2*(n:ℝ)+1) := Real.log_nonneg (by linarith)
  have ln40 : 0 ≤ Real.log (4*(n:ℝ)) := Real.log_nonneg (by linarith)
  have h4 : 1 ≤ X^4 := one_le_pow₀ hx
  have h4L : 1 ≤ X^4*L := one_le_mul_of_one_le_of_one_le h4 hl
  have h4LL : L ≤ X^4*L^2 := by
    calc
      L = 1*L := by ring
      _ ≤ (X^4*L)*L := mul_le_mul_of_nonneg_right h4L l0
      _ = _ := by ring
  have hdk : δ⁻¹ ^ (2:ℕ) ≤ (P*X^2)^2 := pow_le_pow_left₀ did hdi _
  have hk : (netSize n δ:ℝ) ≤ kCoeff P * (X^4*L) := by
    unfold netSize kCoeff
    apply round_le h4L (by positivity)
    calc
      _ ≤ 128*(P*X^2)^2*L := by gcongr
      _ = _ := by ring
  have hk0 : 0 ≤ kCoeff P := by unfold kCoeff; positivity
  have member (q : ℝ) (hq : 0 ≤ q) (hb : q ≤ L) :
      (netSize n δ:ℝ)*q ≤ kCoeff P * (X^4*L^2) := by
    calc
      _ ≤ (kCoeff P*(X^4*L))*L := mul_le_mul hk hb hq (by positivity)
      _ = _ := by ring
  have cEnt : (netSize n δ:ℝ)*Real.log (2*(n:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ ≤
      (kCoeff P+2)*(X^4*L^2) := by
    linarith [member _ ln30 ln3, lnn.trans h4LL, lξ.trans h4LL]
  have rEnt : (netSize n δ:ℝ)*Real.log (n:ℝ) - Real.log ξ ≤
      (kCoeff P+1)*(X^4*L^2) := by
    linarith [member _ lnn0 lnn, lξ.trans h4LL]
  have h6 : 1 ≤ U*X^6*L^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hx)) (one_le_pow₀ hl)
  have h5 : 1 ≤ U*X^5*L^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hx)) (one_le_pow₀ hl)
  have hpre : 4*D/δ ≤ 4096*U*(P*X^2) := by
    rw [div_eq_mul_inv]
    have t := mul_le_mul (show 4*D ≤ 4096*U by linarith) hdi did (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold columnDraws cCoeff
    apply round_le h6 (by positivity)
    calc
      _ ≤ (4*D/δ)*((kCoeff P+2)*(X^4*L^2)) :=
        mul_le_mul_of_nonneg_left cEnt (by positivity)
      _ ≤ (4096*U*(P*X^2))*((kCoeff P+2)*(X^4*L^2)) :=
        mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = _ := by ring
  · unfold rowDraws rCoeff
    apply round_le h5 (by positivity)
    rw [div_eq_mul_inv]
    calc
      _ ≤ ((kCoeff P+1)*(X^4*L^2))*η⁻¹ := mul_le_mul_of_nonneg_right rEnt heta
      _ ≤ ((kCoeff P+1)*(X^4*L^2))*(U*(V*X)) := mul_le_mul_of_nonneg_left
        (hetab.trans (mul_le_mul_of_nonneg_left hT u0)) (by positivity)
      _ = _ := by ring
  · unfold empiricalDraws eCoeff
    apply round_le h4L (by positivity)
    calc
      _ ≤ (δ⁻¹)^2*(2*L) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ (P*X^2)^2*(2*L) := mul_le_mul_of_nonneg_right hdk (by positivity)
      _ = _ := by ring

end Paper01.Upper.DenseCounts
