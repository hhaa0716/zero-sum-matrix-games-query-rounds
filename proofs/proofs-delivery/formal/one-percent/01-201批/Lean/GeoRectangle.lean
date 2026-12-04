import NearSamplingColumns
import NearPrefix

/-! Conditional rectangle counts when an independent permutation chooses
the marked physical rows and the column permutation has an exposed exterior. -/

namespace Paper01.GeoRectangle
open Finset NearSimulation NearSamplingColumns NearSamplingRows Lean01.UniformCompletion
open scoped Classical

private def rearrange {α : Type*} : (α × α) × α ≃ α × (α × α) where
  toFun v := (v.1.1, v.2, v.1.2)
  invFun v := ((v.1, v.2.2), v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cell_count {n : ℕ} [NeZero n] (sz : ℕ → ℕ) (m : ℕ) (base : World n)
    (q : Cell n) (f u : ℕ) (hu : u ≤ sz (m/2)) (hcap : sz (m/2) ≤ n)
    (hpos : 0 < sz (m/2)) :
    ((univ.filter (fun v : World n × Equiv.Perm (Fin n) =>
      prefixKey sz m v.1 = prefixKey sz m base ∧
        (v.2.symm q.1).val < f ∧ (v.1.2.symm q.2).val < u)).card : ℝ) ≤
      (univ.filter (fun v : World n × Equiv.Perm (Fin n) =>
        prefixKey sz m v.1 = prefixKey sz m base)).card * ((f:ℝ)/n * u / (sz (m/2):ℝ)) := by
  classical
  let A := fiber (NearSamplingRows.prefix n ((m+1)/2)) base.1
  let B := wholeFiber (∅ : Finset (Fin n)) (upper (sz (m/2))) (Equiv.refl (Fin n)) base.2
  let E := B.filter (fun p => p.1.symm q.1 ∈ NearSamplingRows.prefix n f ∧
    (p.2.symm q.2).val < u)
  have total : (univ.filter (fun v : World n × Equiv.Perm (Fin n) =>
      prefixKey sz m v.1 = prefixKey sz m base)).card = (A ×ˢ B).card := by
    apply Finset.card_equiv rearrange
    rintro ⟨⟨row,col⟩,aux⟩
    simp [A,B,rearrange,wholeFiber,prefixKey_eq]
  have hit : (univ.filter (fun v : World n × Equiv.Perm (Fin n) =>
      prefixKey sz m v.1 = prefixKey sz m base ∧ (v.2.symm q.1).val < f ∧
        (v.1.2.symm q.2).val < u)).card = (A ×ˢ E).card := by
    apply Finset.card_equiv rearrange
    rintro ⟨⟨row,col⟩,aux⟩
    simp [A,B,E,rearrange,wholeFiber,prefixKey_eq,and_assoc]
  have joint := joint_count (∅ : Finset (Fin n)) (NearSamplingRows.prefix n f)
    (sz (m/2)) u hcap hu (by simp) (Equiv.refl (Fin n)) base.2 q
  change E.card * ((n-(∅ : Finset (Fin n)).card)*sz (m/2)) ≤
    ((NearSamplingRows.prefix n f).card*u)*B.card at joint
  simp only [card_empty, Nat.sub_zero] at joint
  have count : E.card * (n*sz (m/2)) ≤ (f*u)*B.card :=
    joint.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (prefix_card_le n f)))
  have countReal : (E.card:ℝ) * ((n:ℝ)*sz (m/2)) ≤ ((f:ℝ)*u)*B.card := by
    exact_mod_cast count
  have denominator : (0:ℝ) < (n:ℝ)*sz (m/2) :=
    mul_pos (by exact_mod_cast NeZero.pos n) (by exact_mod_cast hpos)
  rw [hit,total,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (A.card:ℝ) * (((f:ℝ)*u)*B.card / ((n:ℝ)*sz (m/2))) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ denominator).mpr countReal) (Nat.cast_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

#print axioms cell_count
end Paper01.GeoRectangle
