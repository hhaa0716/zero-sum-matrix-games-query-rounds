import M5Budget
namespace Review.Manuscript
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}
variable {Ω : Type}

open Unified BinaryReduction
open scoped Topology

def priced (D : InputClass) (t : WholeWindow.Task) (a s : ℝ) (R : ℕ) :=
  ∃ q : ℕ → ℝ, FrontBudget.ExponentBudget a q ∧
    ∀ n : ℕ, ∀ [NeZero n], capped n D t s (q n) R

def single (D : InputClass) (t : WholeWindow.Task) (s : ℝ) (R : ℕ) :=
  ∃ q : ℕ → ℝ, TightWholeWindow.SingleLogBudget q ∧
    ∀ n : ℕ, ∀ [NeZero n], capped n D t s (q n) R

variable {R : ℕ} {a : ℝ}
theorem priced_of_path (h : PathFeasible D t a s R) : priced D t a s R := by
  obtain ⟨q,b,g⟩ := h
  exact ⟨q,b,fun n _ => (models R).1 (g n)⟩

theorem feasible_of_priced (h : priced D t a s R) : Unified.Feasible D t a s R := by
  obtain ⟨q,b,g⟩ := h
  exact ⟨q,b,fun n _ => (models R).2 (g n)⟩

theorem theoremA (D : InputClass) (t : WholeWindow.Task) (ha : 0≤a) (ha1 : a<1)
    (hs : 0<s) (hs1 : s<1) :
    let B := opt (priced D t a s)
    IsLeast {R | priced D t a s R} B ∧
    1/(24*√(s*max a s)) < (B:ℝ) ∧ (B:ℝ) ≤ 2322/√(s*max a s) :=
  Unified.theoremA D t ha ha1 hs hs1 _ (fun _ => priced_of_path) (fun _ => feasible_of_priced)

def window (s : ℝ) (M : ℕ → Prop) :=
  IsLeast {R | M R} (opt M) ∧ 2*depth s ≤ opt M ∧
  opt M ≤ 2*depth s + (if 1/s = (⌈1/s⌉₊:ℝ) then 5 else 3) ∧
  2 - 2*s ≤ s * opt M ∧ s * opt M ≤ 2 + 5*s

theorem theoremB (D : InputClass) (t : WholeWindow.Task) (hs : 0<s) (hs1 : s<1)
    (ha : 0 ≤ a) (ha1 : a < 1/(depth s:ℝ)) :
    window s (priced D t a s) ∧ window s (single D t s) := by
  refine ⟨Unified.theoremB D t hs hs1 ha1 _ (fun _ h => priced_of_path (h.weaken ha))
    (fun _ => feasible_of_priced),Unified.theoremB D t hs hs1 ha1 _ ?_ ?_⟩
  · rintro i ⟨q,b,g⟩
    exact ⟨q,b,fun n _ => (models i).1 (g n)⟩
  · rintro i ⟨q,b,g⟩
    exact Unified.SingleLog.weaken ha ⟨q,b,fun n _ => (models i).2 (g n)⟩

theorem uniform_limit (D : InputClass) (t : WholeWindow.Task) (f : ℝ → ℝ)
    (h : ∀ x : ℝ, 0<x → x<1 → 0≤f x ∧ f x≤x) :
    Tendsto (fun x => x*(opt (priced D t (f x) x):ℝ)) (𝓝[>] 0) (𝓝 2) := by
  apply WindowLimit.coefficient_two (fun x => opt (priced D t (f x) x))
  intro x hx hx4
  have hx1 : x<1 := by linarith
  have b := (theoremB D t hx hx1 (h x hx hx1).1 (Unified.thin hx hx1 (h x hx hx1).2)).1
  have hc := (ceil_data hx hx1).2.2
  obtain ⟨_,lo,hi,_⟩ := b
  split at hi <;> omega

#print axioms theoremA
#print axioms theoremB
#print axioms uniform_limit
end
end Review.Manuscript

