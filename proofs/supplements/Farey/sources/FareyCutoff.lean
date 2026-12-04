import Mathlib.Data.Nat.Log
import Mathlib

/-! Arithmetic of the dyadic widths used by the multistage Farey solver.
The public last stage is indexed by `cut (D*D)`. For a value whose reduced
denominator is q, the smaller index `cut (q*D)` suffices to decode every
certified interval. Both indices refer to the same public schedule. -/

namespace Paper01.FareyCutoff

def cut (d : ℕ) := Nat.clog 2 (2*d)

noncomputable def width (i : ℕ) : ℝ := 1/(2:ℝ)^i

theorem cut_le_iff {d i : ℕ} : cut d ≤ i ↔ 2*d ≤ 2^i :=
  Nat.clog_le_iff_le_pow (by decide)

theorem cut_mono {d e : ℕ} (h : d ≤ e) : cut d ≤ cut e :=
  Nat.clog_mono_right _ (Nat.mul_le_mul_left _ h)

theorem qD_cut_le {q D : ℕ} (hq : q ≤ D) : cut (q*D) ≤ cut (D*D) :=
  cut_mono (Nat.mul_le_mul_right _ hq)

theorem pow_pre_lt {d i : ℕ} (h : i < cut d) : 2^i < 2*d :=
  lt_of_not_ge (fun h' => h.not_ge (cut_le_iff.mpr h'))

theorem pow_cut_nat_lt {d : ℕ} (hd : 0 < d) : 2^(cut d) < 4*d := by
  have step : cut d ≠ 0 := by
    intro z
    have small := (cut_le_iff (d := d) (i := 0)).mp z.le
    simp only [pow_zero] at small
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero step
  have prev := pow_pre_lt (d := d) (i := i) (by omega)
  rw [hi,pow_succ]
  omega

theorem pow_cut_lt {d : ℕ} (hd : 0 < d) : (2:ℝ)^(cut d) < 4*d := by
  exact_mod_cast pow_cut_nat_lt hd

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_le_one (i : ℕ) : width i ≤ 1 := by
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem width_lt_of_cut_le {d i : ℕ} (hd : 0 < d) (h : cut d ≤ i) :
    width i < 1/(d:ℝ) := by
  have larger : d < 2^i := lt_of_lt_of_le (by omega : d < 2*d) (cut_le_iff.mp h)
  exact one_div_lt_one_div_of_lt (by exact_mod_cast hd) (by exact_mod_cast larger)

theorem width_lt_qD {q D i : ℕ} (hq : 0 < q) (hD : 0 < D) (h : cut (q*D) ≤ i) :
    width i < 1/((q:ℝ)*D) := by
  simpa only [Nat.cast_mul] using width_lt_of_cut_le (Nat.mul_pos hq hD) h

theorem gap_at_last {D : ℕ} (hD : 0 < D) :
    width (cut (D*D)) < 1/(D:ℝ)^2 := by
  simpa only [sq] using width_lt_qD hD hD (le_refl (cut (D*D)))

theorem inverse_width (i : ℕ) : 1/width i = (2:ℝ)^i := by simp [width]

theorem inverse_sq_width (i : ℕ) : 1/(width i)^2 = ((2:ℝ)^i)^2 := by simp [width]

private theorem geom_two (m : ℕ) :
    (∑ i ∈ Finset.range m, (2:ℝ)^i) = 2^m-1 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

private theorem geom_four (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), ((2:ℝ)^i)^2) ≤ 2*((2:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ (2:ℝ) m]
    nlinarith [sq_nonneg ((2:ℝ)^m)]

theorem sum_pre {d : ℕ} (hd : 0 < d) :
    (∑ i : Fin (cut d), (2:ℝ)^(i:ℕ)) < 4*d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i),geom_two]
  linarith [pow_cut_lt hd]

theorem sum_inverse {d : ℕ} (hd : 0 < d) :
    (∑ i : Fin (cut d+1), 1/width i) ≤ 8*d := by
  simp_rw [inverse_width]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i),geom_two,pow_succ]
  linarith [pow_cut_lt hd]

theorem sum_inverse_sq {d : ℕ} (hd : 0 < d) :
    (∑ i : Fin (cut d+1), 1/(width i)^2) ≤ 32*(d:ℝ)^2 := by
  simp_rw [inverse_sq_width]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((2:ℝ)^i)^2)]
  refine (geom_four _).trans ?_
  have h := pow_cut_lt hd
  have p : 0 ≤ (2:ℝ)^(cut d) := by positivity
  nlinarith [mul_self_le_mul_self p h.le]

/-- The per-stage classical budgets sum to a pathwise bound even when no
stage stops early. The coefficient B is arbitrary and input-independent. -/
theorem round_budget {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 ≤ B)
    (R : Fin (cut d+1) → ℕ) (hR : ∀ i, (R i:ℝ) ≤ B/width i) :
    ((∑ i, R i : ℕ):ℝ) ≤ 8*B*d := by
  push_cast
  calc
    _ ≤ ∑ i : Fin (cut d+1), B / width i := Finset.sum_le_sum fun i _ => hR i
    _ = B * (∑ i : Fin (cut d+1), 1/width i) := by simp [Finset.mul_sum,div_eq_mul_inv]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (sum_inverse hd) hB]

theorem query_budget {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (Q : Fin (cut d+1) → ℕ) (hQ : ∀ i, (Q i:ℝ) ≤ C/(width i)^2) :
    ((∑ i, Q i : ℕ):ℝ) ≤ 32*C*(d:ℝ)^2 := by
  push_cast
  calc
    _ ≤ ∑ i : Fin (cut d+1), C/(width i)^2 := Finset.sum_le_sum fun i _ => hQ i
    _ = C * (∑ i : Fin (cut d+1), 1/(width i)^2) := by simp [Finset.mul_sum,div_eq_mul_inv]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (sum_inverse_sq hd) hC]

/-- The dyadic querying coefficient can be absorbed by *any* fixed positive
strict-budget coefficient, uniformly over the permitted public caps D. -/
theorem eventually_strict_budget (K C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ,
      (D:ℝ)^2 ≤ Real.log n / Real.log (Real.log n) →
      K*n*Real.log n*(D:ℝ)^4 ≤ C*n*(Real.log n)^3 := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := Real.tendsto_log_atTop.comp hx
  filter_upwards [hx.eventually_ge_atTop 0,hy.eventually_ge_atTop 1,
    hy.eventually_ge_atTop (K / C)] with n hn hlog hcoef
  intro D hD
  let x := Real.log (n:ℝ)
  let y := Real.log x
  change 0 ≤ x at hn
  change 1 ≤ y at hlog
  change K / C ≤ y at hcoef
  change (D:ℝ)^2 ≤ x / y at hD
  have cy : K ≤ C*y := by simpa only [mul_comm C y] using (div_le_iff₀ hC).mp hcoef
  have dy := (le_div_iff₀ (show 0 < y by linarith)).mp hD
  have d2 : (D:ℝ)^2 ≤ x := by
    nlinarith [mul_nonneg (sq_nonneg (D:ℝ)) (sub_nonneg.mpr hlog)]
  calc
    _ = (n:ℝ)*x*((K*(D:ℝ)^2)*(D:ℝ)^2) := by ring
    _ ≤ (n:ℝ)*x*(((C*y)*(D:ℝ)^2)*(D:ℝ)^2) := by gcongr
    _ = (n:ℝ)*x*(C*((D:ℝ)^2*y)*(D:ℝ)^2) := by ring
    _ ≤ (n:ℝ)*x*(C*x*x) := by gcongr
    _ = _ := by ring

#print axioms width_lt_qD
#print axioms sum_pre
#print axioms round_budget
#print axioms query_budget
#print axioms eventually_strict_budget

end Paper01.FareyCutoff
