import Curve

/-! The expected-cost converse uses a larger class than the paper.
The pathwise upper bound uses a smaller one. The same inequalities therefore
hold for every intervening measurability convention, without assuming that
the optima for expected and hard budgets are equal. -/
namespace Unified
open Paper01 BinaryReduction WholeWindow Filter
open scoped Topology Classical
noncomputable section

variable {a s : ℝ}
def opt (M : ℕ → Prop) := sInf {R | M R}

theorem attain {M : ℕ → Prop} {B : ℕ} (h : M B) :
    IsLeast {R | M R} (opt M) ∧ opt M ≤ B :=
  ⟨⟨Nat.sInf_mem ⟨_,h⟩, fun _ h' => Nat.sInf_le h'⟩,Nat.sInf_le h⟩

theorem theoremA (D : InputClass) (t : WholeWindow.Task) (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) (M : ℕ → Prop)
    (includePath : ∀ R, PathFeasible D t a s R → M R)
    (expect : ∀ R, M R → Feasible D t a s R) :
    IsLeast {R | M R} (opt M) ∧
    1/(24*Real.sqrt (s*max a s)) < (opt M:ℝ) ∧
    (opt M:ℝ) ≤ 2322/Real.sqrt (s*max a s) := by
  obtain ⟨R,hi,run⟩ := curveUpper D t ha ha1 hs hs1
  obtain ⟨h,hR⟩ := attain (includePath R run)
  exact ⟨h,curveLower D t ha ha1 hs hs1 (expect _ h.1),(Nat.cast_le.mpr hR).trans hi⟩

/-- A single statement also admits the single-log model: it lies between
pathwise single-log and expected exponent budgets. -/
theorem theoremB (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1)
    (hthin : a < 1/(depth s:ℝ)) (M : ℕ → Prop)
    (includePath : ∀ R, PathLog D t s R → M R)
    (expect : ∀ R, M R → Feasible D t a s R) :
    IsLeast {R | M R} (opt M) ∧ 2*depth s ≤ opt M ∧
    opt M ≤ 2*depth s + (if 1/s = (⌈1/s⌉₊:ℝ) then 5 else 3) ∧
    2 - 2*s ≤ s * opt M ∧ s * opt M ≤ 2 + 5*s := by
  obtain ⟨h,hR⟩ := attain (includePath _ (sharp D t hs hs1))
  have lo := lower hs hs1 hthin (expect _ h.1)
  refine ⟨h,lo,hR,?_⟩
  have hc := (ceil_data hs hs1).2.2
  unfold cap at hR
  apply WindowLimit.scaled_bounds s hs
  · omega
  · split at hR <;> omega

theorem theoremB_limit (D : InputClass) (t : WholeWindow.Task)
    (f : ℝ → ℝ) (M : ℝ → ℕ → Prop)
    (h : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ f x ∧ f x ≤ x)
    (includePath : ∀ x R, PathLog D t x R → M x R)
    (expect : ∀ x R, M x R → Feasible D t (f x) x R) :
    Tendsto (fun x : ℝ => x * (opt (M x):ℝ)) (𝓝[>] 0) (𝓝 2) := by
  apply WindowLimit.coefficient_two (fun x => opt (M x))
  intro x hx hx4
  have hx1 : x < 1 := by linarith
  obtain ⟨_,lo,hi,_⟩ := theoremB D t hx hx1 (thin hx hx1 (h x hx hx1).2) (M x)
    (includePath x) (expect x)
  have hc := (ceil_data hx hx1).2.2
  split at hi <;> omega

/-- Concrete version for pathwise queries. No model hypotheses. -/
theorem hardA (D : InputClass) (t : WholeWindow.Task) (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    let B := opt (PathFeasible D t a s)
    IsLeast {R | PathFeasible D t a s R} B ∧
    1/(24*Real.sqrt (s*max a s)) < (B:ℝ) ∧ (B:ℝ) ≤ 2322/Real.sqrt (s*max a s) :=
  theoremA D t ha ha1 hs hs1 _ (fun _ h => h) (fun _ h => h.forget)

theorem hardB (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hthin : a < 1/(depth s:ℝ)) :
    2*depth s ≤ best D t a s ∧
    best D t a s ≤ opt (PathFeasible D t a s) ∧
    opt (PathFeasible D t a s) ≤ opt (PathLog D t s) ∧
    opt (PathLog D t s) ≤ cap s := by
  obtain ⟨hLog,c⟩ := attain (sharp D t hs hs1)
  obtain ⟨hExp,e⟩ := attain (PathLog.weaken ha hLog.1)
  have leastE := least D t hs hs1 ha
  exact ⟨lower hs hs1 hthin leastE.1,leastE.2 (PathFeasible.forget hExp.1),e,c⟩

#print axioms theoremA
#print axioms theoremB
#print axioms theoremB_limit
#print axioms hardA
#print axioms hardB
end
end Unified

