import G2Model
import G2Exist
namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
open Finset Batch2
open scoped Classical
noncomputable section
universe u
variable {n : ℕ} {ε Q : ℝ}

namespace BiQuery
open HalfResponse

theorem full [NeZero n] (g : Goal) (h : 0 ≤ ε) : feasible n g ε ((n:ℝ)^2) := by
  choose sol opt using (fun A : Bi n => nash_any A)
  let a : Rule (Cell n) (ℚ × ℚ) := fun _ _ => univ.toList
  refine from_pair (a:=a) (out:=fun t => sol (decode t)) g 1 ?_
  intro B _
  have covers : addresses (Adaptive.run a (fun _ => B) 1) = univ := by
    rw [addr_succ a B 0]
    simp [a]
  have dec : decode (Adaptive.run a (fun _ => B) 1) = B :=
    funext fun c => known a B 1 c (by rw [covers];exact mem_univ _)
  dsimp only
  rw [dec,covers]
  exact ⟨by simp [Cell,sq],relax (opt B) h⟩

def complexity (n : ℕ) (g : Goal) (s : ℝ) := sInf {q | feasible n g s q}

theorem lower {g : Goal} {a : ℝ} [NeZero n] (h : 0 ≤ ε)
    (l : ∀ q, feasible n g ε q → a ≤ q) : a ≤ complexity n g ε :=
  le_csInf ⟨_,full g h⟩ (fun q hq => l q hq)

theorem linear_lower [NeZero n] (g : Goal) (h : 0 ≤ ε) (hu : ε < 1) :
    2*(n:ℝ)/3 - 1/(1-ε) ≤ complexity n g ε := by
  apply lower h
  intro q hq
  obtain ⟨Ω,m,μ,pr,p⟩ := to_general hq
  exact cce_expected hu p

theorem linear_upper [NeZero n] (g : Goal) (h : 1/2 ≤ ε) (hu : ε < 1) :
    complexity n g ε ≤ ((2*n-1:ℕ):ℝ) := by
  refine csInf_le (s:={q | feasible n g ε q}) ⟨2*(n:ℝ)/3 - 1/(1-ε),?_⟩ (upper g h)
  intro q hq
  obtain ⟨Ω,m,μ,pr,p⟩ := to_general hq
  exact cce_expected hu p

theorem small (g : Goal) (h : 0 < ε) (hu : ε < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*n*log (log n) ≤ complexity n g ε := by
  obtain ⟨c,hc,hf⟩ := cce_loglog.{0} h.le hu
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,eventually_ge_atTop (1:ℕ)] with n f n1
  let : NeZero n := ⟨by omega⟩
  apply lower h.le
  intro q hq
  obtain ⟨Ω,m,μ,pr,p⟩ := to_general hq
  exact f μ p

theorem subhalf (g : Goal) (h : 0 < ε) (hu : ε < 1/2) :
    Tendsto (fun n : ℕ => complexity n g ε / n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [cce_superlinear.{0} h.le hu b,eventually_ge_atTop (1:ℕ)] with n f n1
  let : NeZero n := ⟨by omega⟩
  apply (le_div_iff₀ (Nat.cast_pos.mpr n1 : (0:ℝ) < n)).mpr
  apply lower h.le
  intro q hq
  obtain ⟨Ω,m,μ,pr,p⟩ := to_general hq
  exact f μ p

def LinearRate (g : Goal) (s : ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c*n ≤ complexity n g s ∧ complexity n g s ≤ C*n

/-- Linear scale iff the tolerance is at least one half. The superlinear
side concerns the actual infimum, not just an attained budget. -/
theorem threshold (g : Goal) (h : 0 < ε) (hu : ε < 1) :
    (LinearRate g ε ↔ 1/2 ≤ ε) ∧
    (ε < 1/2 → Tendsto (fun n : ℕ => complexity n g ε / n) atTop atTop) ∧
    (ε < 1/4 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*n*log (log n) ≤ complexity n g ε) := by
  refine ⟨⟨?_,?_⟩,subhalf g h,small g h⟩
  · rintro ⟨_,C,_,_,up⟩
    by_contra! lo
    obtain ⟨n,⟨_,u⟩,l,z⟩ := (up.and (((subhalf g h lo).eventually
      (eventually_ge_atTop (C+1))).and (eventually_ge_atTop (1:ℕ)))).exists
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr z
    have b := (le_div_iff₀ np).mp l
    linarith
  · intro he
    refine ⟨1/3,2,by norm_num,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (3*(1/(1-ε))))]
      with n n1 big
    let : NeZero n := ⟨by omega⟩
    constructor
    · change 3*(1/(1-ε)) ≤ (n:ℝ) at big
      linarith [linear_lower (n:=n) g h.le hu]
    · refine (linear_upper (n:=n) g he hu).trans ?_
      exact (Nat.cast_le.mpr (Nat.sub_le (2*n) 1)).trans_eq (by push_cast; rfl)

#print axioms full
#print axioms linear_lower
#print axioms linear_upper
#print axioms threshold
end BiQuery
end
end Complexity
