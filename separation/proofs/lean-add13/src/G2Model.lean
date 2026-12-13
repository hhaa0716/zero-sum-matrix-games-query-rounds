import G2Count
import G2CCE
import G2Upper
namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
open Finset Batch2
open scoped Classical
noncomputable section
universe u
variable {n : ℕ} {ε Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open RowSearch

theorem cce_expected [NeZero n] (he : ε < 1) (alg : GeneralCCE n μ ε Q) :
    2*(n:ℝ)/3 - 1/(1-ε) ≤ Q := by
  obtain ⟨ask,out,Y,C,W,ok⟩ := alg
  obtain ⟨zero,_,_,_,hC,hQ⟩ := ok _ blank_ok
  have d (i : Fin n) := ok _ (spike_ok i)
  refine by_rows (μ:=μ) (fun i => W (spike i)) (C (blank n))
    (fun i => (d i).2.1) (fun i => (d i).2.2.1) hC hQ ?_
  intro w
  refine on_tape (ask w) (fun h => (marginals (out w h)).1)
    (fun A => (marginals (Y A w)).1) _ (fun i => w ∈ W (spike i)) he ?_ ?_ ?_
  · obtain ⟨t,ht⟩ := zero w
    exact ⟨t,fun k hk => ⟨congrArg (fun p => (marginals p).1) (ht k hk).1,(ht k hk).2⟩⟩
  · intro i
    obtain ⟨t,ht⟩ := (d i).1 w
    exact ⟨t,fun k hk => congrArg (fun p => (marginals p).1) (ht k hk).1⟩
  · exact fun i wi => cce_spike i ((d i).2.2.2.1 w wi)

namespace BiQuery

inductive Goal | nash | cce

def Answer (n : ℕ) : Goal → Type
  | .nash => Actions n
  | .cce => Joint n

def valid (A : Bi n) (s : ℝ) : (g : Goal) → Answer n g → Prop
  | .nash, p => Nash A s p
  | .cce, p => CCE A s p

def readable {Ω : Type*} [MeasurableSpace Ω] : (g : Goal) → (Ω → Answer n g) → Prop
  | .nash, f => ∀ i, Measurable (fun w => ((f w : Actions n).1.val i)) ∧
      Measurable (fun w => ((f w : Actions n).2.val i))
  | .cce, f => ∀ c, Measurable (fun w => (f w : Joint n).val c)

/-- A common private tape, history-only decisions and first stopping. 
The cost counts distinct profiles, each returning both rational payoffs. -/
def feasible (n : ℕ) (g : Goal) (s q : ℝ) :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), let := m
  ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (ask : Ω → Rule (Cell n) (ℚ × ℚ)) (stop : Ω → Report n → Bool)
    (out : Ω → Report n → Answer n g),
  (∀ j r (p : List (Cell n) → Prop), MeasurableSet {w | p (ask w j r)}) ∧
  (∀ r, MeasurableSet {w | stop w r = true}) ∧
  (∀ r, readable g (fun w => out w r)) ∧
  ∃ time : Bi n → Ω → ℕ, ∀ A, bounded A →
    let tr := fun w => Adaptive.run (ask w) (fun _ => A) (time A w)
    let c := fun w => ((addresses (tr w)).card:ℝ)
    let success := {w | valid A s g (out w (tr w))}
    (∀ w, (∀ j<time A w, stop w (Adaptive.run (ask w) (fun _ => A) j)=false) ∧
      stop w (tr w)=true) ∧
    Measurable (time A) ∧ Measurable c ∧ Integrable c μ ∧ (∫ w, c w ∂μ) ≤ q ∧
    MeasurableSet success ∧ 2/3 ≤ μ.real success

def cut (z : Report n → Bool) : Report n → Report n
  | [] => []
  | b::r => if z (cut z r) then cut z r else b::r

def freeze (q : Rule (Cell n) (ℚ × ℚ)) (z : Report n → Bool) : Rule (Cell n) (ℚ × ℚ) :=
  fun i r => if z (cut z r) then [] else q i r

variable {q : Rule (Cell n) (ℚ × ℚ)} {z : Report n → Bool} {A : Bi n}

theorem prior (l : ℕ) (h : ∀ j<l, z (Adaptive.run q (fun _ => A) j)=false) :
    Adaptive.run (freeze q z) (fun _ => A) l = Adaptive.run q (fun _ => A) l ∧
    cut z (Adaptive.run (freeze q z) (fun _ => A) l) = Adaptive.run q (fun _ => A) l := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨e,b⟩ := ih (fun j hj => h j (by omega))
    have m := h i (Nat.lt_succ_self _)
    have c : freeze q z i (Adaptive.run (freeze q z) (fun _ => A) i) =
        q i (Adaptive.run q (fun _ => A) i) := by rw [freeze,b,m];simp [e]
    simp only [Adaptive.run,c,cut,b,m,Bool.false_eq_true,if_false]
    simp only [e,and_self]

theorem stopped (l : ℕ) (h : ∀ j<l, z (Adaptive.run q (fun _ => A) j)=false)
    (yes : z (Adaptive.run q (fun _ => A) l)=true) (k : ℕ) (hk : l≤k) :
    cut z (Adaptive.run (freeze q z) (fun _ => A) k) = Adaptive.run q (fun _ => A) l ∧
    addresses (Adaptive.run (freeze q z) (fun _ => A) k) =
      addresses (Adaptive.run q (fun _ => A) l) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨(prior l h).2,congrArg addresses (prior l h).1⟩
  | succ i _ ih =>
    have c : freeze q z i (Adaptive.run (freeze q z) (fun _ => A) i) = [] := by
      rw [freeze,ih.1,yes,if_pos rfl]
    simp only [Adaptive.run,c,List.map_nil,cut,ih.1,yes,if_true,addresses,ih.2,List.toFinset_nil,
      Finset.union_empty,and_self]

def asJoint : (g : Goal) → Answer n g → Joint n
  | .nash, p => product p
  | .cce, p => p

theorem to_general {g : Goal} (alg : feasible n g ε Q) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), let := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ GeneralCCE n μ ε Q := by
  obtain ⟨Ω,m,ν,pr,ask,z,out,_,_,_,d,ok⟩ := alg
  let l := fun A w => Adaptive.run (ask w) (fun _ => A) (d A w)
  refine ⟨Ω,m,ν,pr,fun w => freeze (ask w) (z w),
    fun w r => asJoint g (out w (cut (z w) r)),
    fun A w => asJoint g (out w (l A w)),fun A w => (addresses (l A w)).card,
    fun A => {w | valid A ε g (out w (l A w))},?_⟩
  intro B hB
  obtain ⟨stop,_,_,hi,c,hm,hp⟩ := ok B hB
  refine ⟨fun w => ⟨d B w,fun k hk => ?_⟩,hm,hp,?_,hi,c⟩
  · have b := stopped _ (stop w).1 (stop w).2 k hk
    exact ⟨congrArg (fun r => asJoint g (out w r)) b.1,
      congrArg (fun a => (Finset.card a:ℝ)) b.2⟩
  · intro w hw
    cases g
    · exact nash_to_cce hw
    · exact hw

theorem from_pair (g : Goal) {a : Rule (Cell n) (ℚ × ℚ)} {out : Report n → Actions n}
    (d : ℕ) (ok : ∀ B : Bi n, bounded B →
      let l := Adaptive.run a (fun _ => B) d
      ((addresses l).card : ℝ) ≤ Q ∧ Nash B ε (out l)) : feasible n g ε Q := by
  let toOut : (t : Goal) → Report n → Answer n t
    | .nash, r => out r
    | .cce, r => product (out r)
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,fun _ => a,
    fun _ r => decide (d ≤ r.length),fun _ => toOut g,fun _ _ _ => (Set.toFinite _).measurableSet,
    fun _ => (Set.toFinite _).measurableSet,?_,fun _ _ => d,?_⟩
  · intro r
    cases g
    · exact fun _ => ⟨measurable_of_finite _,measurable_of_finite _⟩
    · exact fun _ => measurable_of_finite _
  intro B hb
  have len (j : ℕ) : (Adaptive.run a (fun _ => B) j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [Adaptive.run,ih]
  have win : valid B ε g (toOut g (Adaptive.run a (fun _ => B) d)) := by
    cases g
    · exact (ok B hb).2
    · exact nash_to_cce (ok B hb).2
  refine ⟨fun w => by simp [len],measurable_const,measurable_const,integrable_const _,?_,
    (Set.toFinite _).measurableSet,?_⟩
  · simpa using (ok B hb).1
  · simp [win];norm_num

theorem relax {B : Bi n} {p : Actions n} {t : ℝ} (u : Nash B ε p) (h : ε ≤ t) : Nash B t p :=
  ⟨fun i => (u.1 i).trans (by gcongr),fun j => (u.2 j).trans (by gcongr)⟩

theorem upper [NeZero n] (g : Goal) (he : 1/2 ≤ ε) :
    feasible n g ε ((2*n-1:ℕ):ℝ) := by
  obtain ⟨a,out,H⟩ := g2Upper n
  apply from_pair (a:=a) (out:=out) g 2
  intro B hb
  exact ⟨Nat.cast_le.mpr (H B hb 2 le_rfl).1,relax (H B hb 2 le_rfl).2.1 he⟩

#print axioms upper
#print axioms to_general
#print axioms cce_expected
end BiQuery
end
end Complexity
