import TightPool

/-! An endpoint proposal uses three independent uniforms. The gate may
depend on the row sampled from the first uniform. -/
namespace Paper01.GapEndUniform
open MeasureTheory Paper01.Upper TightPool
open scoped Classical BigOperators
noncomputable section

abbrev Raw := UniformTriple.Seeds
abbrev rawLaw : Measure Raw := UniformTriple.seedLaw
variable {n : ℕ} [NeZero n]

def draw (p : Dist n) (a : Fin n → unitInterval) (q : Dist n) (z : Raw) :
    Option (Fin n × Fin n) :=
  let i := one p z.1
  if one (coinDist (a i)) z.2.1 = 0 then some (i,one q z.2.2) else none

def weight (p : Dist n) (a : Fin n → unitInterval) (q : Dist n) :
    Option (Fin n × Fin n) → ℝ
  | none => 1 - successRate p a
  | some ij => p.val ij.1 * (a ij.1).val * q.val ij.2

private theorem fiber (p : Dist n) (a : Fin n → unitInterval) (q : Dist n)
    (i j : Fin n) :
    {z | draw p a q z = some (i,j)} = {u | one p u = i} ×ˢ
      ({u | one (coinDist (a i)) u = 0} ×ˢ {u | one q u = j}) := by
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_prod,draw]
  by_cases h : one (coinDist (a (one p z.1))) z.2.1 = 0
  · simp only [h,if_true,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,hj⟩
      exact ⟨hi,hi ▸ h,hj⟩
    · rintro ⟨hi,_,hj⟩
      exact ⟨hi,hj⟩
  · simp only [h,if_false,reduceCtorEq,false_iff,not_and]
    intro hi hg
    exact False.elim (h (hi.symm ▸ hg))

private theorem some_atom (p : Dist n) (a : Fin n → unitInterval) (q : Dist n)
    (i j : Fin n) :
    MeasurableSet {z | draw p a q z = some (i,j)} ∧
    rawLaw.real {z | draw p a q z = some (i,j)} = weight p a q (some (i,j)) := by
  rw [fiber]
  constructor
  · exact ((one_meas p) (measurableSet_singleton i)).prod
      (((one_meas (coinDist (a i))) (measurableSet_singleton 0)).prod
        ((one_meas q) (measurableSet_singleton j)))
  · rw [rawLaw,UniformTriple.seedLaw,measureReal_prod_prod,measureReal_prod_prod,
      one_atom,one_atom,one_atom]
    simp [weight,coinDist,mul_assoc]

theorem atom (p : Dist n) (a : Fin n → unitInterval) (q : Dist n)
    (o : Option (Fin n × Fin n)) :
    MeasurableSet {z | draw p a q z = o} ∧
    rawLaw.real {z | draw p a q z = o} = weight p a q o := by
  cases o with
  | some ij => exact some_atom p a q ij.1 ij.2
  | none =>
    let E := fun ij : Fin n × Fin n => {z | draw p a q z = some ij}
    have hm (ij : Fin n × Fin n) : MeasurableSet (E ij) :=
      (some_atom p a q ij.1 ij.2).1
    have hj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j h
      exact Set.disjoint_left.mpr fun _ hi hj => h (Option.some.inj (hi.symm.trans hj))
    have cover : {z | draw p a q z = none} = (⋃ ij, E ij)ᶜ := by
      ext z
      cases hd : draw p a q z <;> simp [E,hd]
    rw [cover]
    refine ⟨(MeasurableSet.iUnion hm).compl, ?_⟩
    rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hm),measureReal_iUnion_fintype hj hm]
    have he (ij : Fin n × Fin n) : rawLaw.real (E ij) =
        p.val ij.1 * (a ij.1).val * q.val ij.2 := (some_atom p a q ij.1 ij.2).2
    simp only [he,Fintype.sum_prod_type,← Finset.mul_sum,q.property.2,mul_one,weight,successRate]

#print axioms atom
end
end Paper01.GapEndUniform
