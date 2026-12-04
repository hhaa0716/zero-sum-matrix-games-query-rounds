import NearSamplingColumns

/-! The guard is a uniform random set of columns and the marked rows are
independently relabelled.  A fixed first batch hits their Cartesian product
with probability at most its number of queries times r*k/n². -/
namespace Paper01.GuardCollision
open Finset Paper01.NearSamplingColumns Lean01.UniformCompletion
open scoped Classical

abbrev World (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev Address (n : ℕ) := Fin n × Fin n

def Hit {n : ℕ} (r k : ℕ) (w : World n) (q : Address n) : Prop :=
  (w.1.symm q.1).val < r ∧ (w.2.symm q.2).val < k

/-- Finite counts, before division by the positive number of permutations. -/
theorem one_cell {n r k : ℕ} (hr : r ≤ n) (hk : k ≤ n) (q : Address n) :
    (univ.filter (fun w : World n => Hit r k w q)).card * (n*n) ≤
      (r*k) * Fintype.card (World n) := by
  classical
  let e := Equiv.refl (Fin n)
  have hu : upper (n := n) n = ∅ := by
    ext a
    simp [Nat.not_le_of_lt a.isLt]
  have hf : wholeFiber (∅ : Finset (Fin n)) (upper n) e e = univ := by
    rw [hu]
    ext w
    simp [wholeFiber]
  have h := joint_count (∅ : Finset (Fin n)) (lower r) n k (le_refl _) hk
    (by simp) e e q
  rw [hf, lower_card r hr] at h
  have event : (univ.filter (fun w : World n =>
      w.1.symm q.1 ∈ lower r ∧ (w.2.symm q.2).val < k)) =
      (univ.filter (fun w : World n => Hit r k w q)) := by
    ext w
    constructor
    · intro hw
      have hmem := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, (mem_lower.mp hmem.1), hmem.2⟩
    · intro hw
      have hmem : Hit r k w q := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, (mem_lower.mpr hmem.1), hmem.2⟩
  rw [event] at h
  simpa only [card_empty, Nat.sub_zero, card_univ] using h

theorem fixed_batch_count {n r k : ℕ} (hr : r ≤ n) (hk : k ≤ n)
    (qs : List (Address n)) :
    (univ.filter (fun w : World n => ∃ q ∈ qs, Hit r k w q)).card * (n*n) ≤
      qs.length * (r*k) * Fintype.card (World n) := by
  classical
  let E (q : Address n) : Finset (World n) := univ.filter (fun w => Hit r k w q)
  have he : (univ.filter (fun w : World n => ∃ q ∈ qs, Hit r k w q)) =
      qs.toFinset.biUnion E := by
    ext w
    simp [E]
  rw [he]
  calc
    _ ≤ (∑ q ∈ qs.toFinset, (E q).card) * (n*n) :=
      Nat.mul_le_mul_right _ (card_biUnion_le ..)
    _ = ∑ q ∈ qs.toFinset, (E q).card * (n*n) := sum_mul ..
    _ ≤ ∑ _q ∈ qs.toFinset, (r*k) * Fintype.card (World n) :=
      sum_le_sum fun q _ => one_cell hr hk q
    _ = qs.toFinset.card * ((r*k) * Fintype.card (World n)) := by simp
    _ ≤ qs.length * ((r*k) * Fintype.card (World n)) :=
      Nat.mul_le_mul_right _ (List.toFinset_card_le qs)
    _ = _ := by simp only [Nat.mul_assoc]

/-- Relative frequency under independently uniform row and column permutations. -/
theorem fixed_batch_probability {n r k : ℕ} (hn : 0 < n) (hr : r ≤ n) (hk : k ≤ n)
    (qs : List (Address n)) :
    ((univ.filter (fun w : World n => ∃ q ∈ qs, Hit r k w q)).card : ℝ) /
      Fintype.card (World n) ≤ (qs.length : ℝ) * (r/n) * (k/n) := by
  have hw : (0 : ℝ) < Fintype.card (World n) := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := fixed_batch_count hr hk qs
  have hh :
      ((univ.filter (fun w : World n => ∃ q ∈ qs, Hit r k w q)).card : ℝ) *
        ((n:ℝ)*n) ≤ (qs.length : ℝ) * ((r:ℝ)*k) * Fintype.card (World n) := by
    exact_mod_cast h
  apply (div_le_iff₀ hw).mpr
  field_simp [ne_of_gt hn']
  nlinarith only [hh]

#print axioms fixed_batch_probability
end Paper01.GuardCollision
