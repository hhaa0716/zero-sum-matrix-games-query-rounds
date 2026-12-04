import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Conditional exponential moments on a finite, history-dependent probability tree.
Histories store the newest sample first.  In particular, neither transition
weights nor the signed errors below need be independent across stages.
-/

namespace Paper01.GapNoiseTree
noncomputable section
open Finset

variable {ι : Type*} [Fintype ι]

/-- A finite branching law at every history. -/
structure Kernel (ι : Type*) [Fintype ι] where
  w : List ι → ι → ℝ
  nonneg : ∀ h a, 0 ≤ w h a
  total : ∀ h, ∑ a, w h a = 1

/-- Expectation over all continuations of the given length. -/
def mean (P : Kernel ι) (F : List ι → ℝ) : ℕ → List ι → ℝ
  | 0,h => F h
  | t+1,h => ∑ a, P.w h a * mean P F t (a::h)

/-- Cumulative edge payments along the actual path. -/
def acc (f : List ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | a::h => acc f h + f h a

/-- Product of edge factors along the actual path. -/
def product (Z : List ι → ι → ℝ) : List ι → ℝ
  | [] => 1
  | a::h => product Z h * Z h a

theorem mean_one (P : Kernel ι) (t : ℕ) (h : List ι) :
    mean P (fun _ => 1) t h = 1 := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => simpa [mean, ih] using P.total h

theorem mean_mono_length (P : Kernel ι) (F G : List ι → ℝ) (t : ℕ) (h : List ι)
    (bound : ∀ p : List ι, p.length = h.length + t → F p ≤ G p) :
    mean P F t h ≤ mean P G t h := by
  induction t generalizing h with
  | zero => exact bound h (by simp)
  | succ t ih =>
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg h a)
    apply ih
    intro p hp
    apply bound p
    simp only [List.length_cons] at hp
    omega

theorem mean_scale (P : Kernel ι) (c : ℝ) (F : List ι → ℝ) (t : ℕ) (h : List ι) :
    mean P (fun p => c * F p) t h = c * mean P F t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [mean, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)

omit [Fintype ι] in
theorem product_pos (Z : List ι → ι → ℝ) (hZ : ∀ h a, 0 < Z h a) (p : List ι) :
    0 < product Z p := by
  induction p with
  | nil => exact zero_lt_one
  | cons a p ih => exact mul_pos ih (hZ p a)

/-- The normalized product bound obtained by iterated conditional expectations. -/
theorem mean_product_le (P : Kernel ι) (Z : List ι → ι → ℝ) (v : ℝ)
    (hZ : ∀ h a, 0 < Z h a) (mgf : ∀ h, ∑ a, P.w h a * Z h a ≤ Real.exp v)
    (t : ℕ) (h : List ι) :
    mean P (product Z) t h ≤ product Z h * Real.exp ((t : ℝ) * v) := by
  induction t generalizing h with
  | zero => simp [mean]
  | succ t ih =>
    calc
      mean P (product Z) (t+1) h ≤
          ∑ a, P.w h a * (product Z (a::h) * Real.exp ((t : ℝ)*v)) :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih _) (P.nonneg h a))
      _ = (product Z h * Real.exp ((t : ℝ)*v)) * ∑ a, P.w h a * Z h a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by simp only [product]; ring)
      _ ≤ (product Z h * Real.exp ((t : ℝ)*v)) * Real.exp v :=
        mul_le_mul_of_nonneg_left (mgf h) (mul_nonneg (product_pos Z hZ h).le (Real.exp_pos _).le)
      _ = product Z h * Real.exp (((t+1 : ℕ) : ℝ)*v) := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
        ring

omit [Fintype ι] in
theorem charge_path (Z err kl : List ι → ι → ℝ) (lam : ℝ)
    (hZ : ∀ h a, 0 < Z h a)
    (step : ∀ h a, lam * |err h a| ≤ kl h a + Real.log 2 + Real.log (Z h a))
    (p : List ι) :
    lam * acc (fun h a => |err h a|) p ≤
      acc kl p + (p.length : ℝ)*Real.log 2 + Real.log (product Z p) := by
  induction p with
  | nil => simp [acc, product]
  | cons a p ih =>
    simp only [acc, product, List.length_cons, Nat.cast_succ]
    rw [Real.log_mul (product_pos Z hZ p).ne' (hZ p a).ne', mul_add, add_mul, one_mul]
    linarith [step p a]

/-- A pathwise KL budget, together with a conditional MGF, controls the
actual mass of a large sum of posterior-selected absolute errors. -/
theorem posterior_tail (P : Kernel ι) (Z err kl : List ι → ι → ℝ)
    (lam v K α : ℝ) (T : ℕ) (hα : 0 < α)
    (hZ : ∀ h a, 0 < Z h a)
    (mgf : ∀ h, ∑ a, P.w h a * Z h a ≤ Real.exp v)
    (step : ∀ h a, lam * |err h a| ≤ kl h a + Real.log 2 + Real.log (Z h a))
    (budget : ∀ h : List ι, h.length = T → acc kl h ≤ K) :
    mean P (fun h => if K + (T : ℝ)*(v + Real.log 2) + Real.log (1/α) ≤
        lam * acc (fun p a => |err p a|) h then 1 else 0) T [] ≤ α := by
  classical
  let I : List ι → ℝ := fun h => if K + (T : ℝ)*(v + Real.log 2) + Real.log (1/α) ≤
      lam * acc (fun p a => |err p a|) h then 1 else 0
  let c := Real.exp ((T : ℝ)*v) / α
  have hc : 0 < c := div_pos (Real.exp_pos _) hα
  have leaf (h : List ι) (hh : h.length = T) : c * I h ≤ product Z h := by
    dsimp only [I]
    split
    next bad =>
      rw [mul_one]
      have charge := charge_path Z err kl lam hZ step h
      rw [hh] at charge
      have hl : (T : ℝ)*v + Real.log (1/α) ≤ Real.log (product Z h) := by
        nlinarith [budget h hh]
      have he := Real.exp_le_exp.mpr hl
      rw [Real.exp_add, Real.exp_log (by positivity : 0 < (1:ℝ)/α),
        Real.exp_log (product_pos Z hZ h)] at he
      dsimp only [c]
      simpa only [div_eq_mul_inv, one_mul] using he
    next => simpa using (product_pos Z hZ h).le
  have hh := mean_mono_length P (fun h => c * I h) (product Z) T []
    (fun h eq => leaf h (by simpa using eq))
  rw [mean_scale] at hh
  have hm := mean_product_le P Z v hZ mgf T []
  simp only [product, one_mul] at hm
  change mean P I T [] ≤ α
  apply (le_of_mul_le_mul_left _ hc : _ ≤ _)
  calc c * mean P I T [] ≤ Real.exp ((T : ℝ)*v) := hh.trans hm
    _ = c * α := by dsimp [c]; field_simp

#print axioms posterior_tail
end
end Paper01.GapNoiseTree
