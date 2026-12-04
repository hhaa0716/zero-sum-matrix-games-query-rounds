import TightPool

namespace Paper01.TightPool
open MeasureTheory Paper01.Upper
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]

def mass (p : Dist n) (a : Fin n → unitInterval) : Option (Fin n) → ℝ
  | none => 1-successRate p a
  | some j => p.val j * (a j).val

omit [NeZero n] in
theorem mass_total (p : Dist n) (a : Fin n → unitInterval) : ∑ o, mass p a o = 1 := by
  simp [Fintype.sum_option, mass, successRate]

omit [NeZero n] in
theorem successRate_mem (p : Dist n) (a : Fin n → unitInterval) :
    successRate p a ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (p.property.1 j) (a j).property.1
  · calc
      _ ≤ ∑ j, p.val j := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (p.property.1 j) (a j).property.2
      _ = 1 := p.property.2

private theorem fiber (p : Dist n) (a : Fin n → unitInterval) (j : Fin n) :
    {z | slot p a z = some j} =
      {u | one p u = j} ×ˢ {u | one (coinDist (a j)) u = 0} := by
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_prod,slot,label]
  by_cases e : one p z.1 = j
  · by_cases h : one (coinDist (a j)) z.2 = 0 <;> simp [e,h]
  · by_cases h : one (coinDist (a (one p z.1))) z.2 = 0 <;> simp [e,h]

private theorem some_event (p : Dist n) (a : Fin n → unitInterval) (j : Fin n) :
    MeasurableSet {z | slot p a z = some j} ∧
    slotLaw.real {z | slot p a z = some j} = mass p a (.some j) := by
  rw [fiber]
  refine ⟨((one_meas p) (measurableSet_singleton j)).prod
    ((one_meas (coinDist (a j))) (measurableSet_singleton 0)), ?_⟩
  rw [measureReal_prod_prod,one_atom,one_atom]
  simp [coinDist,mass]

theorem slot_atom (p : Dist n) (a : Fin n → unitInterval) (o : Option (Fin n)) :
    MeasurableSet {z | slot p a z = o} ∧
    slotLaw.real {z | slot p a z = o} = mass p a o := by
  cases o with
  | some j => exact some_event p a j
  | none =>
    let E := fun j : Fin n => {z | slot p a z = some j}
    have cover : {z | slot p a z = none} = (⋃ j, E j)ᶜ := by
      ext z
      cases h : slot p a z <;> simp [E,h]
    have hm (j : Fin n) : MeasurableSet (E j) := (some_event p a j).1
    have hj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun z hi hj => hij (Option.some.inj (hi.symm.trans hj))
    rw [cover]
    refine ⟨(MeasurableSet.iUnion hm).compl, ?_⟩
    rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hm), measureReal_iUnion_fintype hj hm]
    simp only [E, fun j => (some_event p a j).2]
    rfl

private def addHit (_ : ℕ) (s o : Option (Fin n)) : Option (Fin n) :=
  match s with | none => o | some j => some j

private theorem run_eq (p : Dist n) (a : Fin n → unitInterval) (d t : ℕ)
    (s : Option (Fin n)) (z : Seeds d) :
    UniformTree.run (fun _ _ => slot p a) addHit d t s z = addHit t s (first p a d z) := by
  induction d generalizing t s with
  | zero => cases s <;> rfl
  | succ d ih =>
    rw [UniformTree.run,ih]
    cases s <;> cases h0 : slot p a (z 0) <;> simp [addHit,first,h0]

private def tree (p : Dist n) (a : Fin n → unitInterval)
    (j : Option (Fin n)) (d t : ℕ) (s : Option (Fin n)) : ℝ :=
  TrialTree.probability (fun _ _ => mass p a) addHit (· = j) d t s

omit [NeZero n] in
private theorem tree_locked (p : Dist n) (a : Fin n → unitInterval) (j : Option (Fin n))
    (d t : ℕ) (k : Fin n) :
    tree p a j d t (some k) = if some k = j then 1 else 0 := by
  induction d generalizing t with
  | zero => by_cases h : some k = j <;> simp [tree,TrialTree.probability,h]
  | succ d ih =>
    change (∑ o, mass p a o * tree p a j d (t+1) (some k)) = _
    simp only [ih, ← Finset.sum_mul,mass_total,one_mul]

omit [NeZero n] in
private theorem tree_none (p : Dist n) (a : Fin n → unitInterval) (d t : ℕ) :
    tree p a none d t none = (1-successRate p a)^d := by
  induction d generalizing t with
  | zero => simp [tree,TrialTree.probability]
  | succ d ih =>
    change (∑ o, mass p a o * tree p a none d (t+1) o) = _
    rw [Fintype.sum_option]
    simp [tree_locked,ih,mass,pow_succ,mul_comm]

omit [NeZero n] in
private theorem tree_some_mul (p : Dist n) (a : Fin n → unitInterval) (d t : ℕ) (j : Fin n) :
    tree p a (some j) d t none * successRate p a =
      (1-(1-successRate p a)^d) * mass p a (some j) := by
  induction d generalizing t with
  | zero => simp [tree,TrialTree.probability]
  | succ d ih =>
    change (∑ o, mass p a o * tree p a (some j) d (t+1) o) * _ = _
    rw [Fintype.sum_option]
    simp only [tree_locked, Option.some.injEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [mass,add_mul,mul_assoc, ih,pow_succ]
    ring

private theorem first_tree (p : Dist n) (a : Fin n → unitInterval) (d : ℕ) (j : Option (Fin n)) :
    MeasurableSet {z | first p a d z = j} ∧
      (law d).real {z | first p a d z = j} = tree p a j d 0 none := by
  have spec := UniformTree.event_law slotLaw (fun _ _ => mass p a)
    (fun _ _ => slot p a) addHit (· = j)
    (fun _ _ o => (slot_atom p a o).1) (fun _ _ o => (slot_atom p a o).2) d 0 none
  simpa [run_eq,addHit,tree,law] using spec

theorem first_meas (p : Dist n) (a : Fin n → unitInterval) (d : ℕ) (j : Option (Fin n)) :
    MeasurableSet {z | first p a d z = j} := (first_tree p a d j).1

theorem first_none (p : Dist n) (a : Fin n → unitInterval) (d : ℕ) :
    (law d).real {z | first p a d z = none} = (1-successRate p a)^d :=
  (first_tree p a d none).2.trans (tree_none p a d 0)

theorem first_some (p : Dist n) (a : Fin n → unitInterval) (d : ℕ) (j : Fin n)
    (hz : 0 < successRate p a) :
    (law d).real {z | first p a d z = some j} =
      (1-(1-successRate p a)^d) * (p.val j*(a j).val/successRate p a) := by
  rw [(first_tree p a d (some j)).2]
  have h := tree_some_mul p a d 0 j
  change _ = _ * (p.val j*(a j).val) at h
  field_simp
  nlinarith only [h]

#print axioms first_some
#print axioms first_none
end
end Paper01.TightPool

