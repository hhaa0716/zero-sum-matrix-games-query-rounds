import UniformTriple
import UniformTree

/-! One prequeried pool. Proposal addresses depend only on the anchor
distribution and the first component of each seed. The second component
decides acceptance using the score of this proposal. -/
namespace Paper01.TightPool
open MeasureTheory Paper01.Upper
noncomputable section
open scoped BigOperators Classical

abbrev Slot := unitInterval × unitInterval
abbrev Seeds (d : ℕ) := Fin d → Slot
abbrev slotLaw : Measure Slot :=
  (volume : Measure unitInterval).prod volume
abbrev law (d : ℕ) : Measure (Seeds d) :=
  Measure.pi (fun _ : Fin d => slotLaw)

variable {n : ℕ} [NeZero n]
abbrev Dist (n : ℕ) := stdSimplex ℝ (Fin n)

def one {m : ℕ} [NeZero m] (p : Dist m) (u : unitInterval) : Fin m :=
  UniformBlocks.drawBlock 1 p u 0

theorem one_meas {m : ℕ} [NeZero m] (p : Dist m) : Measurable (one p) :=
  (measurable_pi_apply 0).comp (UniformBlocks.drawBlock_spec 1 p).1

theorem one_atom {m : ℕ} [NeZero m] (p : Dist m) (j : Fin m) :
    (volume : Measure unitInterval).real {u | one p u = j} = p.val j := by
  have eq : {u | one p u = j} = {u | UniformBlocks.drawBlock 1 p u = fun _ => j} := by
    ext u
    constructor
    · intro h
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      exact h
    · intro h
      exact congrFun h 0
  rw [eq, UniformTriple.block_atom]
  simp [SamplingHit.drawWeight]

def label (p : Dist n) (z : Slot) : Fin n := one p z.1

def coinDist (u : unitInterval) : Dist 2 :=
  ⟨![u.val,1-u.val], by
    constructor
    · intro j
      fin_cases j <;> simp [u.property.1, u.property.2]
    · simp [Fin.sum_univ_two]⟩

def slot (p : Dist n) (acc : Fin n → unitInterval) (z : Slot) : Option (Fin n) :=
  let j := label p z
  if one (coinDist (acc j)) z.2 = 0 then some j else none

def first (p : Dist n) (acc : Fin n → unitInterval) :
    (d : ℕ) → Seeds d → Option (Fin n)
  | 0, _ => none
  | d+1, z =>
    match slot p acc (z 0) with
    | some j => some j
    | none => first p acc d (fun i => z i.succ)

def successRate (p : Dist n) (acc : Fin n → unitInterval) : ℝ :=
  ∑ j, p.val j * (acc j).val

theorem first_local (p : Dist n) (a b : Fin n → unitInterval)
    (d : ℕ) (z : Seeds d) (h : ∀ i, a (label p (z i)) = b (label p (z i))) :
    first p a d z = first p b d z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : slot p a (z 0) = slot p b (z 0) := by simp [slot,h 0]
    cases eq : slot p b (z 0) <;> simp [first, e, eq, ih _ (fun i => h i.succ)]

theorem first_mem (p : Dist n) (a : Fin n → unitInterval) (d : ℕ) (z : Seeds d)
    (j : Fin n) (h : first p a d z = some j) : ∃ i, label p (z i) = j := by
  induction d with
  | zero => simp [first] at h
  | succ d ih =>
    cases h0 : slot p a (z 0) with
    | some v =>
      simp [first,h0] at h
      refine ⟨0, ?_⟩
      simp only [slot] at h0
      split at h0 <;> simp_all
    | none =>
      obtain ⟨i, hi⟩ := ih (fun i => z i.succ) (by simpa [first,h0] using h)
      exact ⟨i.succ, hi⟩

end
end Paper01.TightPool

