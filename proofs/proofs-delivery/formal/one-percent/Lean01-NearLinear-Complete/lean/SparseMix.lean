import SparsePayoff
import InverseMix

/-! The column certificate returned by the feasible branch of the sparse
trial. Both the zero-mass branch and the actual inverse-mass strategy on
the original columns are included. -/

namespace Paper01.Upper.SparsePayoff

open Finset InverseMix
open scoped Classical

/-- The output uses only the candidate vectors and their already computed
threshold masses. In particular it has no input for unqueried matrix cells. -/
noncomputable def mixOutput {n : ℕ} (T : ℕ) (U τ : ℝ) (y : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  if hz : ∃ r : Fin T, mass τ y r = 0 then y (Classical.choose hz : Fin T).val
  else
    let e (r : Fin T) := U * mass τ y r
    mixture (fun r => (1/e r)/(∑ k, 1/e k)) (fun r => y r)

theorem sparse_output_certificate {n m T d : ℕ} {U τ v : ℝ}
    (b : Fin m → ℝ) (c : Fin n → ℝ) (E : Fin m → Fin n → ℝ) (t : ℝ)
    (y : ℕ → Fin n → ℝ) (hT : 0 < T) (hU : 0 < U) (hτ : 0 ≤ τ)
    (hE : ∀ i j, E i j ≤ U) (hdeg : ∀ i, (support (E i)).card ≤ d)
    (hy : ∀ r : Fin T, simplex (y r))
    (hr : ∀ (r : Fin T) i, Read (E i) (b i) t τ y r →
      ∑ j, y r j * (b i + c j + E i j) ≤ v)
    (hv : ∀ r : Fin T, ∑ j, y r j * (t + c j) ≤ v)
    (hm : (∑ r : Fin T, mass τ y r) ≤ 1) :
    simplex (mixOutput T U τ y) ∧
      ∀ i, rowPay (fun i j => b i + c j + E i j) (mixOutput T U τ y) i ≤
        v + U*d*τ + U/(T:ℝ)^2 := by
  classical
  let A (i : Fin m) (j : Fin n) := b i + c j + E i j
  let base := v + U*(d : ℝ)*τ
  let charges (i : Fin m) := univ.filter (fun r : Fin T => Charge (E i) (b i) t τ y r)
  let e (r : Fin T) := U * mass τ y r
  have Tpos : (0 : ℝ) < T := by exact_mod_cast hT
  have Mnon (r : Fin T) : 0 ≤ mass τ y r := by
    exact sum_nonneg (fun j _ => (hy r).1 j)
  have bound (i : Fin m) (r : Fin T) :
      rowPay A (y r) i ≤ base + (if r ∈ charges i then e r else 0) := by
    have step := row_payoff hτ hU.le (hE i) (hdeg i) (hy r).1 (hr r i) (hv r)
    simpa only [A, rowPay, base, e, charges, mem_filter, mem_univ, true_and,
      mul_comm (y r _)] using step
  by_cases hz : ∃ r : Fin T, mass τ y r = 0
  · let r := Classical.choose hz
    have hzero : mass τ y r = 0 := Classical.choose_spec hz
    simp only [mixOutput, dif_pos hz]
    refine ⟨hy r, fun i => ?_⟩
    have he : e r = 0 := by simp [e, hzero]
    have small : rowPay A (y r) i ≤ base := by simpa [he] using bound i r
    exact small.trans (le_add_of_nonneg_right (div_nonneg hU.le (sq_nonneg _)))
  have epos (r : Fin T) : 0 < e r := by
    exact mul_pos hU (lt_of_le_of_ne (Mnon r) (fun h => hz ⟨r, h.symm⟩))
  let Z := ∑ r, 1 / e r
  have Zpos : 0 < Z := inverse_total_pos hT epos
  let ys : Fin T → Fin n → ℝ := fun r => y r
  let weights := fun r => (1/e r)/Z
  simp only [mixOutput, dif_neg hz]
  refine ⟨simplex_mixture (inverseWeight_simplex hT e epos) hy, ?_⟩
  intro i
  have nmarks : (charges i).card ≤ 1 := by
    apply card_le_one.mpr
    intro r h s h'
    exact Fin.ext (charge_unique (mem_filter.mp h).2 (mem_filter.mp h').2)
  have combined := inverse_average hT e (fun r => rowPay A (y r) i) base (charges i) epos
    (fun r hout => by simpa [hout] using bound i r)
    (fun r hin => by simpa [hin] using bound i r)
  have cap : (∑ r, e r) ≤ U := by
    simpa [e, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left hm hU.le
  have hcs : (T : ℝ)^2 ≤ U*Z :=
    (harmonic e epos).trans (mul_le_mul_of_nonneg_right cap Zpos.le)
  have frac : 1/Z ≤ U/(T : ℝ)^2 :=
    (div_le_div_iff₀ Zpos (by positivity)).mpr (by simpa using hcs)
  have bound' : (charges i).card/Z ≤ 1/Z :=
    div_le_div_of_nonneg_right (by exact_mod_cast nmarks) Zpos.le
  change rowPay A (mixture weights ys) i ≤ _
  rw [rowPay_mixture]
  exact combined.trans (add_le_add_right (bound'.trans frac) base)

theorem sparse_column_certificate {n m T d : ℕ} {U τ v : ℝ}
    (b : Fin m → ℝ) (c : Fin n → ℝ) (E : Fin m → Fin n → ℝ) (t : ℝ)
    (y : ℕ → Fin n → ℝ) (hT : 0 < T) (hU : 0 < U) (hτ : 0 ≤ τ)
    (hE : ∀ i j, E i j ≤ U) (hdeg : ∀ i, (support (E i)).card ≤ d)
    (hy : ∀ r : Fin T, simplex (y r))
    (hr : ∀ (r : Fin T) i, Read (E i) (b i) t τ y r →
      ∑ j, y r j * (b i + c j + E i j) ≤ v)
    (hv : ∀ r : Fin T, ∑ j, y r j * (t + c j) ≤ v)
    (hm : (∑ r : Fin T, mass τ y r) ≤ 1) :
    ∃ z, simplex z ∧ ∀ i, rowPay (fun i j => b i + c j + E i j) z i ≤
      v + U*d*τ + U/(T:ℝ)^2 :=
  ⟨_, sparse_output_certificate b c E t y hT hU hτ hE hdeg hy hr hv hm⟩

/-- Exact choices of the paper, with d≥1. -/
theorem sparse_parameters {d : ℕ} (hd : 0 < d) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    let τ := ε/(2*U*d)
    let T := ⌈Real.sqrt (2*U/ε)⌉₊
    0 < T ∧ 0 < τ ∧ U*d*τ + U/(T:ℝ)^2 ≤ ε := by
  intro τ T
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hp, hscale⟩ := InverseMix.ceil_trials (H := 1) (by norm_num) hU hε
  simp only [mul_one] at hp hscale
  have Tpos : 0 < T := hp
  have Treal : (0 : ℝ) < T := by exact_mod_cast Tpos
  have bound : U/(T:ℝ)^2 ≤ ε/2 := by
    apply (div_le_iff₀ (pow_pos Treal 2)).mpr
    change 2*U ≤ ε*(T:ℝ)^2 at hscale
    linarith
  have hs : U*d*τ = ε/2 := by
    dsimp [τ]
    field_simp
  exact ⟨Tpos, div_pos hε (by positivity), by linarith⟩

#print axioms sparse_column_certificate
#print axioms sparse_output_certificate
#print axioms sparse_parameters

end Paper01.Upper.SparsePayoff
