import ExtensionCheck.HiddenSearch

/-! A balanced physical partition for the full-degree candidate search. -/
namespace Paper01.Graph.BalancedBatches

open Finset HiddenSearch

private theorem partition_sizes {A : Type*} [DecidableEq A] (sizes : List ℕ) (U : Finset A)
    (hs : sizes.sum = U.card) :
    ∃ qs : List (Finset A), Fresh U qs ∧ covered qs = U ∧ qs.map Finset.card = sizes := by
  induction sizes generalizing U with
  | nil =>
    have hu : U = ∅ := Finset.card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨[], trivial, hu.symm, rfl⟩
  | cons t ts ih =>
    have hsum : t + ts.sum = U.card := hs
    obtain ⟨q, hq, hc⟩ := exists_subset_card_eq (s := U) (n := t) (by omega)
    obtain ⟨qs, hf, hu, ht⟩ := ih (U \ q) (by rw [card_sdiff_of_subset hq, hc]; omega)
    refine ⟨q :: qs, ⟨hq, hf⟩, ?_, by simp [ht, hc]⟩
    simp only [covered, hu]
    ext x
    by_cases hx : x ∈ q <;> simp [hx, show x ∈ q → x ∈ U from fun hi => hq hi]

private theorem map_card_sum {A : Type*} (qs : List (Finset A)) : (qs.map Finset.card).sum = volume qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [volume, ih]

private theorem sum_replicates (n v : ℕ) : (List.replicate n v).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- The displayed partition has exactly b disjoint parts. Its first h mod b
parts have size h / b + 1 and all remaining parts have size h / b. -/
theorem exists_partition {h b : ℕ} (hb : 0 < b) :
    ∃ qs : List (Finset (Fin h)), Fresh univ qs ∧ covered qs = univ ∧
      qs.map Finset.card = List.replicate (h % b) (h / b + 1) ++
        List.replicate (b - h % b) (h / b) := by
  let r := h % b
  let v := h / b
  have hr : r ≤ b := (Nat.mod_lt _ hb).le
  have heq : r + b*v = h := Nat.mod_add_div h b
  apply partition_sizes
  rw [List.sum_append, sum_replicates, sum_replicates, Finset.card_univ, Fintype.card_fin]
  change r * (v + 1) + (b-r)*v = h
  rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have hm := Nat.mul_le_mul_right v hr
  omega

theorem exists_balanced {h b : ℕ} (hb : 0 < b) :
    ∃ qs : List (Finset (Fin h)), Fresh univ qs ∧ covered qs = univ ∧ volume qs = h ∧
      qs.length = b ∧ ∀ q ∈ qs, (q.card : ℝ) ≤ (h : ℝ) / b + 1 := by
  obtain ⟨qs, hf, hc, hs⟩ := exists_partition (h := h) hb
  have hh : qs.length = b := by
    have H := congrArg List.length hs
    simp only [List.length_map, List.length_append, List.length_replicate] at H
    have hr := Nat.mod_lt h hb
    omega
  have hv : volume qs = h := by
    rw [← map_card_sum, hs, List.sum_append, sum_replicates, sum_replicates]
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
    have hr := (Nat.mod_lt h hb).le
    have hm := Nat.mul_le_mul_right (h/b) hr
    have heq := Nat.mod_add_div h b
    omega
  refine ⟨qs, hf, hc, hv, hh, ?_⟩
  intro q hq
  have hmem : q.card ∈ qs.map Finset.card := List.mem_map_of_mem hq
  rw [hs, List.mem_append] at hmem
  have hcap : q.card ≤ h/b+1 := by
    rcases hmem with h1 | h2
    · obtain ⟨_,he⟩ := List.mem_replicate.mp h1
      omega
    · obtain ⟨_,he⟩ := List.mem_replicate.mp h2
      omega
  have hreal : (↑(h/b) : ℝ) ≤ (h : ℝ)/b := by
    apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
    exact_mod_cast Nat.div_mul_le_self h b
  have hcap' : (q.card : ℝ) ≤ ↑(h/b : ℕ)+1 := by exact_mod_cast hcap
  linarith

#print axioms exists_balanced
end Paper01.Graph.BalancedBatches
