import StageBudget
import DenseCenters

/-! Charging the two clipping scales on both sides of a threshold trial. -/
namespace Paper01.FrontTwoRate

open Finset Real Upper StageBudget DensePotential
noncomputable section

def scale (a e : ℝ) : ℝ := Real.sqrt (a*e)
def small (a e : ℝ) : ℝ := scale a e / (4*a)
def large (a e : ℝ) : ℝ := scale a e / 4
def inner (a e : ℝ) : ℕ := ⌈193 / scale a e⌉₊

theorem thresholds {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    0 < small a e ∧ 0 < large a e ∧ small a e * large a e = e/16 := by
  have hx : 0 < scale a e := Real.sqrt_pos.mpr (mul_pos ha he)
  have hsq : scale a e ^ 2 = a*e := Real.sq_sqrt (mul_nonneg ha.le he.le)
  refine ⟨div_pos hx (by positivity), div_pos hx (by norm_num), ?_⟩
  unfold small large
  field_simp
  nlinarith only [hsq]

/-- At some step all four excess masses lie within their respective bounds.
The row and column charges may be arbitrarily correlated or history-dependent. -/
theorem find_step {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (rS cS rL cL : ℕ → ℝ)
    (hpos : ∀ i < inner a e, 0 ≤ rS i ∧ 0 ≤ cS i ∧ 0 ≤ rL i ∧ 0 ≤ cL i)
    (brS : ∑ i ∈ range (inner a e), rS i ≤ 8/a)
    (bcS : ∑ i ∈ range (inner a e), cS i ≤ 8/a)
    (brL : ∑ i ∈ range (inner a e), rL i ≤ 16)
    (bcL : ∑ i ∈ range (inner a e), cL i ≤ 16) :
    ∃ i < inner a e, rS i ≤ small a e ∧ cS i ≤ small a e ∧
      rL i ≤ large a e ∧ cL i ≤ large a e := by
  have hx : 0 < scale a e := Real.sqrt_pos.mpr (mul_pos ha he)
  let charge i := a*(rS i+cS i) + (rL i+cL i)
  have total : ∑ i ∈ range (inner a e), charge i ≤ 48 := by
    simp only [charge, sum_add_distrib, ← mul_sum]
    linarith [(le_div_iff₀ ha).mp brS, (le_div_iff₀ ha).mp bcS]
  by_contra! failure
  have each (i : ℕ) (hi : i < inner a e) : scale a e / 4 ≤ charge i := by
    obtain ⟨rs,cs,rl,cl⟩ := hpos i hi
    have s (z : ℝ) (h : ¬ z ≤ small a e) : scale a e < (a*z)*4 := by
      have hz : scale a e/(4*a) < z := lt_of_not_ge h
      linarith only [(div_lt_iff₀ (show 0<4*a by positivity)).mp hz]
    by_cases h₁ : rS i ≤ small a e
    · by_cases h₂ : cS i ≤ small a e
      · by_cases h₃ : rL i ≤ large a e
        · have hh := failure i hi h₁ h₂ h₃
          change scale a e/4 < cL i at hh
          dsimp [charge]; nlinarith [mul_nonneg ha.le (add_nonneg rs cs)]
        · have hh : scale a e/4 < rL i := lt_of_not_ge h₃
          dsimp [charge]; nlinarith [mul_nonneg ha.le (add_nonneg rs cs)]
      · dsimp [charge]; nlinarith [s _ h₂, mul_nonneg ha.le rs]
    · dsimp [charge]; nlinarith [s _ h₁, mul_nonneg ha.le cs]
  have lower := sum_le_sum (s := range (inner a e)) (fun i hi => each i (mem_range.mp hi))
  simp only [sum_const, card_range, nsmul_eq_mul] at lower
  have round : 193 ≤ (inner a e : ℝ)*scale a e := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  linarith

def excess {n : ℕ} (p : ℕ → Fin n → ℝ) (b : ℝ) (i : ℕ) : ℝ :=
  clipped (clippingExponent n b) (1/(n:ℝ)) (p i) (p (i+1))

theorem excess_nonneg {n : ℕ} (p : ℕ → Fin n → ℝ) (b : ℝ) (i : ℕ) : 0 ≤ excess p b i := by
  unfold excess clipped
  exact sum_nonneg fun _ _ => le_max_right _ _

/-- Actual centers of an arbitrary nested sequence of restricted games. -/
def Centers {I : Type*} {n : ℕ} (A : I → Fin n → ℝ) (v : ℝ) (T : ℕ)
    (B : ℕ → Finset I) (p : ℕ → Fin n → ℝ) : Prop :=
  (∀ i < T, B i ⊆ B (i+1)) ∧
    ∀ i ≤ T, p i ∈ feasible A (B i) v ∧ ∀ z ∈ feasible A (B i) v,
      potential (potentialDepth n) (p i) ≤ potential (potentialDepth n) z

/-- For actual minimizing centers the four cumulative budgets follow from
the dyadic potential. They are not assumed as premises of this statement. -/
theorem centers_step {I J : Type*} {a e : ℝ} (ha : 0 < a) (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    (A : I → Fin n → ℝ) (C : J → Fin n → ℝ) (v w : ℝ) (B : ℕ → Finset I) (D : ℕ → Finset J)
    (p q : ℕ → Fin n → ℝ) (hp : Centers A v (inner a e) B p) (hq : Centers C w (inner a e) D q) :
    ∃ i < inner a e, excess p a i ≤ small a e ∧ excess q a i ≤ small a e ∧
      excess p (1/2) i ≤ large a e ∧ excess q (1/2) i ≤ large a e := by
  apply find_step ha he _ _ _ _ (fun i _ =>
    ⟨excess_nonneg .., excess_nonneg .., excess_nonneg .., excess_nonneg ..⟩)
  · exact actual_centers_charge hn A B v a ha p hp.1 hp.2
  · exact actual_centers_charge hn C D w a ha q hq.1 hq.2
  · convert actual_centers_charge hn A B v (1/2) (by norm_num) p hp.1 hp.2 using 1 <;> norm_num [excess]
  · convert actual_centers_charge hn C D w (1/2) (by norm_num) q hq.1 hq.2 using 1 <;> norm_num [excess]

/-- Canonical minimizing centers selected using only the revealed constraints. -/
def selected {I : Type*} {n : ℕ} (A : I → Fin n → ℝ) (B : ℕ → Finset I)
    (v : ℝ) (i : ℕ) : Fin n → ℝ := selectCenter (potentialDepth n) (feasible A (B i) v)

theorem selected_centers {I : Type*} {n T : ℕ} (A : I → Fin n → ℝ) (B : ℕ → Finset I)
    (v : ℝ) (nested : ∀ i < T, B i ⊆ B (i+1)) (last : (feasible A (B T) v).Nonempty) :
    Centers A v T B (selected A B v) := by
  refine ⟨nested, ?_⟩
  intro t ht
  have inc : B t ⊆ B T := by
    have sub : ∀ i ≤ T, t ≤ i → B t ⊆ B i := by
      intro i
      induction i with
      | zero => intro _ h; simp only [Nat.le_zero] at h; subst t; rfl
      | succ i ih =>
        intro hi h
        rcases eq_or_lt_of_le h with eq | lt
        · subst t; rfl
        · exact (ih (by omega) (by omega)).trans (nested i (by omega))
    exact sub T le_rfl ht
  obtain ⟨z,hz⟩ := last
  exact selectCenter_spec A (B t) (potentialDepth n) v
    ⟨z, hz.1, fun i hi => hz.2 i (inc hi)⟩

/-- The actual deterministic tie-breaking needs no optimality hypothesis:
nonempty final restrictions and their nesting give the four simultaneous bounds. -/
theorem selected_step {I J : Type*} {a e : ℝ} (ha : 0 < a) (he : 0 < e) {n : ℕ} (hn : 1 ≤ n)
    (A : I → Fin n → ℝ) (C : J → Fin n → ℝ) (v w : ℝ) (B : ℕ → Finset I) (D : ℕ → Finset J)
    (nestedB : ∀ i < inner a e, B i ⊆ B (i+1)) (nestedD : ∀ i < inner a e, D i ⊆ D (i+1))
    (lastB : (feasible A (B (inner a e)) v).Nonempty) (lastD : (feasible C (D (inner a e)) w).Nonempty) :
    ∃ i < inner a e, excess (selected A B v) a i ≤ small a e ∧ excess (selected C D w) a i ≤ small a e ∧
      excess (selected A B v) (1/2) i ≤ large a e ∧ excess (selected C D w) (1/2) i ≤ large a e :=
  centers_step ha he hn A C v w B D _ _
    (selected_centers A B v nestedB lastB) (selected_centers C D w nestedD lastD)

/-- The rounded stage count used above is exactly the one in the geometric
outer scheduler, with its constant expressed in terms of the exponent. -/
theorem schedule_eq (a e : ℝ) :
    inner a e = ⌈Real.sqrt ((193^2/a)/e)⌉₊ := by
  unfold inner scale
  congr 1
  rw [div_div, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 193^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 193)]

def batches (setup per : ℕ) (a : ℝ) (j : ℕ) : ℕ :=
  setup + per * inner a (tolerance j)

/-- Explicit uniform cost summed over the manuscript's `5/8` geometric
brackets. Both the ceiling and the per-stage setup are included. -/
theorem all_batches (setup per : ℕ) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hs1 : s < 1) :
    (∑ j ∈ range (stages s hs), (batches setup per a j : ℝ)) ≤
      (15 * ((setup:ℝ) + 194*per)) / Real.sqrt (a*s) := by
  have sched (j : ℕ) : batches setup per a j = trialBatches setup per (193^2/a) j := by
    unfold batches trialBatches
    rw [schedule_eq]
  simp_rw [sched]
  have h := rounded_batch_bound setup per hs hs1 (show (0:ℝ) ≤ 193^2/a by positivity)
  apply h.trans
  have rootA : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have rootS : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have atMost : Real.sqrt a ≤ 1 := (Real.sqrt_le_sqrt ha1).trans_eq (by simp)
  have ra : Real.sqrt (193^2/a) = 193 / Real.sqrt a := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 193^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 193)]
  have lower : (5/4:ℝ) ≤ Real.sqrt (8/5) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have factor : Real.sqrt (8/5)/(Real.sqrt (8/5)-1) ≤ 5 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have root8 : Real.sqrt 8 ≤ 3 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have geom := mul_le_mul factor root8 (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
  let M := (setup:ℝ) + per * (193 / Real.sqrt a + 1)
  have m0 : 0 ≤ M := by dsimp [M]; positivity
  have mbound : M * Real.sqrt a ≤ (setup:ℝ) + 194*per := by
    have e : (193 / Real.sqrt a + 1)*Real.sqrt a = 193 + Real.sqrt a := by field_simp
    dsimp [M]
    rw [add_mul, mul_assoc, e]
    nlinarith [mul_le_mul_of_nonneg_left atMost (Nat.cast_nonneg setup),
      mul_le_mul_of_nonneg_left atMost (Nat.cast_nonneg per)]
  rw [ra, Real.sqrt_mul ha.le]
  change (M * _ * _)/Real.sqrt s ≤ _
  apply (div_le_div_iff₀ rootS (mul_pos rootA rootS)).mpr
  have innerBound : M * (Real.sqrt (8/5)/(Real.sqrt (8/5)-1)) * Real.sqrt 8 ≤ M*15 := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ m0
    norm_num at geom ⊢
    exact geom
  calc
    _ ≤ (M*15) * (Real.sqrt a * Real.sqrt s) := mul_le_mul_of_nonneg_right innerBound (by positivity)
    _ = 15 * (M * Real.sqrt a) * Real.sqrt s := by ring
    _ ≤ _ := by gcongr

/-- At `a = 1/k` and `s = 1/k²` the explicit schedule scales as `k√k`. -/
theorem critical (setup per : ℕ) (k : ℕ) (hk : 2 ≤ k) :
    let a : ℝ := 1/(k:ℝ)
    let s : ℝ := 1/(k:ℝ)^2
    ∀ hs : 0<s, (∑ j ∈ range (stages s hs), (batches setup per a j : ℝ)) ≤
      (15*((setup:ℝ)+194*per)) * ((k:ℝ)*Real.sqrt k) := by
  dsimp only
  intro hs
  have k0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha1 : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ k0).mpr (by linarith)
  have hs1 : 1/(k:ℝ)^2 < 1 := (div_lt_iff₀ (sq_pos_of_pos k0)).mpr (by nlinarith)
  apply (all_batches setup per (one_div_pos.mpr k0) ha1 hs hs1).trans_eq
  rw [Real.sqrt_mul (by positivity), one_div, one_div, Real.sqrt_inv, Real.sqrt_inv,
    Real.sqrt_sq k0.le]
  field_simp

end
end Paper01.FrontTwoRate
