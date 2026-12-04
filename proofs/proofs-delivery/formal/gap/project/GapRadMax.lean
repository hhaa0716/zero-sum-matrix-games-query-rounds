import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace Paper01.GapRadMax

/-- The weight of a single outcome of independent fair signs. -/
noncomputable def signMass (ι : Type*) [Fintype ι] : ℝ := (1 / 2 : ℝ) ^ Fintype.card ι

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem signMass_nonneg (ι : Type*) [Fintype ι] : 0 ≤ signMass ι := by
  unfold signMass
  positivity

theorem signMass_sum (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ _ : ι → Bool, signMass ι = 1 := by
  simp [signMass]

/-- The Laplace transform of a linear form evaluated on the entire sign cube. -/
theorem sign_mgf {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ ε : ι → Bool, signMass ι * Real.exp (∑ i, sign (ε i) * a i) ≤
      Real.exp (∑ i, (a i) ^ 2 / 2) := by
  classical
  let f (i : ι) (b : Bool) := (1 / 2 : ℝ) * Real.exp (sign b * a i)
  calc
    _ = ∑ ε : ι → Bool, ∏ i, f i (ε i) := by
      apply Finset.sum_congr rfl
      intro ε _
      simp [f, signMass, Finset.prod_mul_distrib, Real.exp_sum]
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ i, Real.exp ((a i) ^ 2 / 2) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg fun b _ => mul_nonneg (by norm_num) (Real.exp_pos _).le
      · intro i _
        have h := Real.cosh_le_exp_half_sq (a i)
        rw [Real.cosh_eq] at h
        simpa [Fintype.sum_bool, f, sign, div_eq_mul_inv, mul_add, add_mul, mul_comm] using h
    _ = _ := (Real.exp_sum ..).symm

/-- An index may be chosen after observing the entire randomness.  The estimate therefore
applies to the absolute maximum by taking a maximizing index on each outcome. -/
theorem abs_selector_log_bound {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp₁ : ∑ ω, p ω = 1)
    (X : Ω → J → ℝ) (choose : Ω → J) {t C : ℝ} (ht : 0 < t)
    (hpos : ∀ j, ∑ ω, p ω * Real.exp (t * X ω j) ≤ Real.exp C)
    (hneg : ∀ j, ∑ ω, p ω * Real.exp (-(t * X ω j)) ≤ Real.exp C) :
    (∑ ω, p ω * |X ω (choose ω)|) ≤
      (Real.log (2 * (Fintype.card J : ℝ)) + C) / t := by
  classical
  let y (ω : Ω) := t * |X ω (choose ω)|
  have hJ : 0 < 2 * (Fintype.card J : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hexp : Real.exp (∑ ω, p ω * y ω) ≤ ∑ ω, p ω * Real.exp (y ω) := by
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le (t := Finset.univ) (fun ω _ => hp ω) hp₁
        (fun ω _ => Set.mem_univ (y ω))
  have hpoint (ω : Ω) : Real.exp (y ω) ≤
      ∑ j, (Real.exp (t * X ω j) + Real.exp (-(t * X ω j))) := by
    apply le_trans _ (Finset.single_le_sum
      (f := fun j => Real.exp (t * X ω j) + Real.exp (-(t * X ω j)))
      (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Finset.mem_univ (choose ω)))
    dsimp [y]
    rcases le_total 0 (X ω (choose ω)) with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-(t * X ω (choose ω)))]
    · rw [abs_of_nonpos h, mul_neg]
      linarith [Real.exp_pos (t * X ω (choose ω))]
  have htotal : (∑ ω, p ω * Real.exp (y ω)) ≤
      (2 * (Fintype.card J : ℝ)) * Real.exp C := by
    calc
      _ ≤ ∑ ω, p ω * ∑ j, (Real.exp (t * X ω j) + Real.exp (-(t * X ω j))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hp ω)
      _ = ∑ j, ((∑ ω, p ω * Real.exp (t * X ω j)) +
                 (∑ ω, p ω * Real.exp (-(t * X ω j)))) := by
        simp_rw [Finset.mul_sum, mul_add]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib]
      _ ≤ ∑ _ : J, (Real.exp C + Real.exp C) :=
        Finset.sum_le_sum fun j _ => add_le_add (hpos j) (hneg j)
      _ = _ := by simp; ring
  have h := hexp.trans htotal
  rw [← Real.exp_log hJ, ← Real.exp_add, Real.exp_le_exp] at h
  apply (le_div_iff₀ ht).2
  calc
    _ = ∑ ω, p ω * y ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ => by dsimp [y]; ring
    _ ≤ _ := h

noncomputable def form {ι : Type*} [Fintype ι] (a : ι → ℝ) (ε : ι → Bool) : ℝ :=
  ∑ i, sign (ε i) * a i

theorem form_mgf {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    ∑ ε : ι → Bool, signMass ι * Real.exp (t * form a ε) ≤
      Real.exp (t ^ 2 * (∑ i, (a i) ^ 2) / 2) := by
  have h := sign_mgf (fun i => t * a i)
  have h₁ (ε : ι → Bool) : t * form a ε = ∑ i, sign (ε i) * (t * a i) := by
    rw [form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : t ^ 2 * (∑ i, (a i) ^ 2) / 2 = ∑ i, (t * a i) ^ 2 / 2 := by
    simp only [Finset.mul_sum, Finset.sum_div, mul_pow]
  simpa only [h₁, h₂] using h

/-- Uniform signs, arbitrary data-dependent choice of a linear form, and a common positive
upper bound on their squared Euclidean norms. -/
theorem rademacher_abs_selector {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [Nonempty J] (a : J → ι → ℝ) (choose : (ι → Bool) → J)
    {V : ℝ} (hV : 0 < V) (ha : ∀ j, ∑ i, (a j i)^2 ≤ V) :
    (∑ ε : ι → Bool, signMass ι * |form (a (choose ε)) ε|) ≤
      Real.sqrt (2 * V * Real.log (2 * (Fintype.card J : ℝ))) := by
  classical
  let L := Real.log (2 * (Fintype.card J : ℝ))
  have hc : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hL : 0 < L := Real.log_pos (by linarith)
  let R := Real.sqrt (2 * V * L)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hsq : R ^ 2 = 2 * V * L := Real.sq_sqrt (by positivity)
  let t := R / V
  have ht : 0 < t := div_pos hR hV
  have hmgf (j : J) (u : ℝ) :
      (∑ ε : ι → Bool, signMass ι * Real.exp (u * form (a j) ε)) ≤
        Real.exp (u ^ 2 * V / 2) :=
    (form_mgf (a j) u).trans (Real.exp_le_exp.mpr (by gcongr; exact ha j))
  have h := abs_selector_log_bound (fun _ : ι → Bool => signMass ι)
    (fun _ => signMass_nonneg ι) (signMass_sum ι)
    (fun ε j => form (a j) ε) choose ht (fun j => hmgf j t)
    (fun j => by simpa only [neg_mul, neg_sq] using hmgf j (-t))
  refine h.trans ((div_le_iff₀ ht).2 ?_)
  change L + (R / V) ^ 2 * V / 2 ≤ R * (R / V)
  field_simp
  nlinarith [hsq]

/-- The usual expectation-of-maximum form. A zero proxy, including the empty sample,
is permitted. -/
theorem rademacher_abs_max {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [Nonempty J] (a : J → ι → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (ha : ∀ j, ∑ i, (a j i)^2 ≤ V) :
    (∑ ε : ι → Bool, signMass ι *
       Finset.univ.sup' Finset.univ_nonempty (fun j => |form (a j) ε|)) ≤
      Real.sqrt (2 * V * Real.log (2 * (Fintype.card J : ℝ))) := by
  classical
  obtain h | h := eq_or_lt_of_le hV
  · subst V
    have haz (j : J) (i : ι) : a j i = 0 := by
      have hle := (Finset.single_le_sum (fun k _ => sq_nonneg (a j k))
        (Finset.mem_univ i)).trans (ha j)
      nlinarith
    simp [form, haz]
  · have hex (ε : ι → Bool) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset J))
        Finset.univ_nonempty (fun j => |form (a j) ε|)
    choose choose _ hchoose using hex
    simp_rw [hchoose]
    exact rademacher_abs_selector a choose h ha

#print axioms rademacher_abs_max

end Paper01.GapRadMax
