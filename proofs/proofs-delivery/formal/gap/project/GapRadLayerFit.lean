import GapRadBoost
import GapRadOpponent

/-! From the uniform hinge event indexed by shell-constrained signed
strategies to a single empirical representative against every actual
opponent. The opponent domain can be infinite. -/
namespace Paper01.GapRad
open Finset Paper01.DenseSampling
open scoped Classical

variable {L H J K V : Type*} [Fintype L] [Fintype H] [DecidableEq H]
  [Fintype J] [Fintype K] [Nonempty K]

/-- A dual test with intercept, an absolute-mass constraint in every
shell, and total absolute mass at most one. -/
structure ShellTest (block : L → H) (b : H → ℝ) where
  z : L → ℝ
  u : ℝ
  mass : (∑ l, |z l|) ≤ 1
  shell : ∀ h, (∑ l : L with block l = h, |z l|) ≤ b h
  intercept : |u| ≤ 1

omit [Fintype H] in
theorem shellTest_nonempty (block : L → H) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h) :
    Nonempty (ShellTest block b) :=
  ⟨⟨fun _ => 0, 0, by simp, fun h => by simpa using hb h, by norm_num⟩⟩

omit [Fintype H] in
def hingeCost {block : L → H} {b : H → ℝ} (A : L → J → ℝ) (t : ShellTest block b)
    (j : J) : ℝ := max ((∑ l, t.z l * A l j) - t.u) 0

omit [Fintype H] [Fintype J] in
theorem hingeCost_range {block : L → H} {b : H → ℝ} (A : L → J → ℝ)
    (hA : ∀ l j, |A l j| ≤ 1) (t : ShellTest block b) (j : J) :
    hingeCost A t j ∈ Set.Icc 0 2 := by
  have h := (Finset.abs_sum_le_sum_abs (fun l => t.z l * A l j) univ).trans
    (sum_le_sum (fun l _ => show |t.z l * A l j| ≤ |t.z l| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hA l j)))
  have h₁ := (le_abs_self _).trans (h.trans t.mass)
  exact ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp t.intercept).1]) (by norm_num)⟩

omit [Fintype H] in
theorem fits_of_shell_event (block : L → H) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h)
    (A : L → J → ℝ) (hA : ∀ l j, |A l j| ≤ 1)
    (Y : V → L → ℝ) (hY : ∀ v l, 0 ≤ Y v l)
    (hYm : ∀ v, (∑ l, Y v l) ≤ 1)
    (hYs : ∀ v h, (∑ l : L with block l = h, Y v l) ≤ b h)
    (p : J → ℝ) (sample : K → J) (D ρ : ℝ) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (event : ∀ t : ShellTest block b, (∑ j, p j * hingeCost A t j) ≤
      (∑ k, hingeCost A t (sample k)) / (Fintype.card K : ℝ) + ρ) :
    Fits (fun v j => ∑ l, Y v l * A l j) (fun j => D * p j) (D * ρ) sample := by
  intro u hu
  have bound (v : V) (j : J) : |∑ l, Y v l * A l j| ≤ 1 := by
    calc
      _ ≤ ∑ l, |Y v l * A l j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, Y v l := sum_le_sum fun l _ => by
        rw [abs_mul, abs_of_nonneg (hY _ _)]
        exact mul_le_of_le_one_right (hY _ _) (hA _ _)
      _ ≤ _ := hYm v
  apply arbitrary_opponents_of_hinge _ p sample D ρ hD hρ bound _ u hu
  intro F z hz t ht
  let a l := ∑ i : F, z i * Y i.val l
  have hm : (∑ l, |a l|) ≤ 1 := signed_shell_mass univ (fun (i : F) => Y i.val)
    (fun i => hY i.val) 1 (by norm_num) (fun i => hYm i.val) z hz
  have hs (h : H) : (∑ l : L with block l = h, |a l|) ≤ b h :=
    signed_shell_mass _ (fun (i : F) => Y i.val) (fun i => hY i.val) (b h) (hb h)
      (fun i => hYs i.val h) z hz
  let test : ShellTest block b := ⟨a, t, hm, hs, abs_le.mpr ht⟩
  have eq (j : J) : dot z (fun (i : F) => ∑ l, Y i.val l * A l j) =
      ∑ l, a l * A l j := by
    simp only [dot, a, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  simp only [eq]
  exact event test

#print axioms fits_of_shell_event
end Paper01.GapRad
