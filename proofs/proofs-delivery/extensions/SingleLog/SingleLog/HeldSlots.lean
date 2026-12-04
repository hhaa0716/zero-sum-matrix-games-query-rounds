import SingleLog.IndexedTape

/-! Exact second moment from two held-out positions of an IID finite
sample. The learner takes the *set* of training labels, so repetitions in
the retained positions and coincidences of the two held-out labels count. -/
namespace Paper01.SingleLog.HeldSlots
open Finset PrivateTape
open scoped BigOperators
noncomputable section
variable {m n : ℕ}

private def restEnum (i j : Fin (m+2)) (hij : i≠j) :
    Fin m ≃ ↥((univ.erase i).erase j) :=
  Fintype.equivOfCardEq (by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    simp only [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hj,
      card_erase_of_mem (mem_univ i), card_univ]
    omega)

/-- A bijection exposing the ordered held-out labels without changing
the multiset of labels at the remaining sample slots. -/
def splitSample (i j : Fin (m+2)) (hij : i≠j) :
    (Fin (m+2) → Fin n) ≃ ((Fin m → Fin n) × (Fin n × Fin n)) := by
  let e := restEnum i j hij
  exact {
    toFun := fun x => (fun a => x (e a).val, x i, x j)
    invFun := fun p k => if hi : k=i then p.2.1 else if hj : k=j then p.2.2 else
      p.1 (e.symm ⟨k, mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩⟩)
    left_inv := by
      intro x
      funext k
      by_cases hi : k=i
      · simp [hi]
      · by_cases hj : k=j
        · simp [hj,hij.symm]
        · simp only [dif_neg hi,dif_neg hj,Equiv.apply_symm_apply]
    right_inv := by
      intro p
      apply Prod.ext
      · funext a
        have hm := (e a).property
        have hj := (mem_erase.mp hm).1
        have hi := (mem_erase.mp (mem_erase.mp hm).2).1
        simp only [dif_neg hi, dif_neg hj]
        exact congrArg p.1 (e.symm_apply_apply a)
      · apply Prod.ext
        · simp
        · simp [hij.symm]
  }

theorem split_pair (i j : Fin (m+2)) (hij : i≠j) (x : Fin (m+2) → Fin n) :
    (splitSample i j hij x).2 = (x i,x j) := rfl

theorem split_rest (i j : Fin (m+2)) (hij : i≠j) (x : Fin (m+2) → Fin n) :
    univ.image (splitSample i j hij x).1 = ((univ.erase i).erase j).image x := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,_,ha⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨(restEnum i j hij a).val,(restEnum i j hij a).property,ha⟩
  · intro hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    let v : ↥((univ.erase i).erase j) := ⟨k,hk⟩
    obtain ⟨a,ha⟩ := (restEnum i j hij).surjective v
    refine mem_image.mpr ⟨a,mem_univ _,?_⟩
    change x (restEnum i j hij a).val = x v.val
    rw [ha]

abbrev doubleHit (L : Finset (Fin n) → Finset (Fin n)) (i j : Fin (m+2))
    (x : Fin (m+2) → Fin n) : Prop :=
  x i ∈ L (((univ.erase i).erase j).image x) ∧ x j ∈ L (((univ.erase i).erase j).image x)

private theorem pair_mean (S : Finset (Fin n)) :
    uniform (fun p : Fin n × Fin n => if p.1 ∈ S ∧ p.2 ∈ S then (1:ℝ) else 0) =
      (S.card:ℝ)^2/(n:ℝ)^2 := by
  have sub : (fun p : Fin n × Fin n => if p.1 ∈ S ∧ p.2 ∈ S then (1:ℝ) else 0) =
      (fun p => if p ∈ S ×ˢ S then 1 else 0) := by
    funext p
    simp only [mem_product]
  rw [sub, uniform]
  have entries : (∑ p : Fin n × Fin n, if p ∈ S ×ˢ S then (1:ℝ) else 0) = ((S ×ˢ S).card:ℝ) := by
    rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _)]
    simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [entries]
  simp [sq]

/-- For any fixed distinct ordered positions their probability of double
violation is the square-cardinality moment of the actual learner trained
on the remaining IID sample, divided by the size of the label square. -/
theorem hit_mean (L : Finset (Fin n) → Finset (Fin n)) (_hn : 0<n)
    (i j : Fin (m+2)) (hij : i≠j) :
    uniform (fun x => if doubleHit L i j x then (1:ℝ) else 0) =
      uniform (fun y : Fin m → Fin n => ((L (univ.image y)).card:ℝ)^2)/(n:ℝ)^2 := by
  let f (p : (Fin m → Fin n) × (Fin n × Fin n)) : ℝ :=
    if p.2.1 ∈ L (univ.image p.1) ∧ p.2.2 ∈ L (univ.image p.1) then 1 else 0
  have same : (fun x => if doubleHit L i j x then (1:ℝ) else 0) =
      fun x => f (splitSample i j hij x) := by
    funext x
    simp only [f, split_pair, split_rest, doubleHit]
  rw [same, IndexedTape.uniform_equiv, uniform_prod]
  change uniform (fun y : Fin m → Fin n => uniform (fun p : Fin n × Fin n =>
    if p.1 ∈ L (univ.image y) ∧ p.2 ∈ L (univ.image y) then (1:ℝ) else 0)) = _
  simp_rw [pair_mean]
  simp only [uniform, ← sum_div]
  ring

#print axioms hit_mean

end
end Paper01.SingleLog.HeldSlots
