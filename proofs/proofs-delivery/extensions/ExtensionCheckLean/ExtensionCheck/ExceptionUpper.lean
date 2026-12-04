import ExtensionCheck.HiddenSearch
import Mathlib.Algebra.Group.Fin.Basic

/-! Random cyclic relabelling of an ordered list of batches. A batch is
paid in full before its replies can cause stopping. -/
namespace Paper01.Graph.ExceptionUpper
open Finset HiddenSearch

variable {h : ℕ} [NeZero h]

/-- Slot i in the public schedule is submitted as candidate i-tape. -/
def label (tape i : Fin h) : Fin h := i - tape

def position (target : Fin h) : Fin h ≃ Fin h where
  toFun w := target + w
  invFun i := i - target
  left_inv w := by simp [add_comm target w]
  right_inv i := by simp [add_comm target (i-target)]

@[simp] theorem label_position (target w : Fin h) : label w (position target w) = target := by
  simp [label, position]

/-- At a queried group, a decision to stop is made from just this group's replies. -/
def visited (mark : Fin h → Bool) (w : Fin h) :
    List (Finset (Fin h)) → List (Finset (Fin h))
  | [] => []
  | q :: qs => q :: (if ∃ i ∈ q, mark (label w i) = true then [] else visited mark w qs)

omit [NeZero h] in
theorem visited_length (mark : Fin h → Bool) (w : Fin h) (qs : List (Finset (Fin h))) :
    (visited mark w qs).length ≤ qs.length := by
  induction qs with
  | nil => simp [visited]
  | cons q qs ih =>
    by_cases H : ∃ i ∈ q, mark (label w i) = true <;> simp [visited, H, ih]

omit [NeZero h] in
theorem found {mark : Fin h → Bool} {w : Fin h} {i : Fin h} (hi : mark (label w i) = true)
    (qs : List (Finset (Fin h))) (hm : i ∈ covered qs) :
    ∃ j ∈ covered (visited mark w qs), mark (label w j) = true := by
  induction qs with
  | nil => simp [covered] at hm
  | cons q qs ih =>
    by_cases H : ∃ z ∈ q, mark (label w z) = true
    · obtain ⟨z, hz, hy⟩ := H
      exact ⟨z, by simp [visited, *, covered], hy⟩
    · have hn : i ∉ q := fun hq => H ⟨i, hq, hi⟩
      obtain ⟨z, hz, hy⟩ := ih (by simpa [covered, hn] using hm)
      exact ⟨z, by simp [visited, H, covered, hz], hy⟩

theorem volume_visited_le {mark : Fin h → Bool} {target : Fin h}
    (ht : mark target = true) (w : Fin h) (qs : List (Finset (Fin h))) :
    volume (visited mark w qs) ≤ firstHitCost (position target w) qs := by
  induction qs with
  | nil => simp [visited, volume, firstHitCost]
  | cons q qs ih =>
    by_cases H : ∃ i ∈ q, mark (label w i) = true
    · simp [visited, H, volume, firstHitCost]
    · have hf : position target w ∉ q :=
        fun hi => H ⟨_, hi, by simpa using ht⟩
      simpa [visited, H, volume, firstHitCost, hf] using Nat.add_le_add_left ih q.card

omit [NeZero h] in
/-- Sum of squared block sizes is controlled by maximum block size times total size. -/
theorem energy_le_size (qs : List (Finset (Fin h))) (c : ℝ)
    (hb : ∀ q ∈ qs, (q.card : ℝ) ≤ c) : energy qs ≤ c * volume qs := by
  induction qs with
  | nil => simp [volume, energy]
  | cons q qs ih =>
    have hh := mul_le_mul_of_nonneg_right (hb q (by simp)) (show (0 : ℝ) ≤ q.card by positivity)
    have hq := ih (fun j hj => hb j (by simp [hj]))
    simp only [energy, volume, Nat.cast_add, mul_add]
    nlinarith only [hh, hq]

theorem target_batch_mean (qs : List (Finset (Fin h))) (target : Fin h)
    (hf : Fresh univ qs) (hv : volume qs = h) :
    (∑ w : Fin h, (firstHitCost (position target w) qs : ℝ)) / h =
      (h:ℝ)/2 + energy qs / (2*h) := by
  have hs := uniform_survival_sum qs univ hf
  have he := survival_identity qs (h:ℝ)
  simp only [card_univ, Fintype.card_fin] at hs
  rw [hv] at he
  rw [(position target).sum_comp (fun i => (firstHitCost i qs : ℝ)), hs]
  have hp : (h:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne h)
  field_simp [hp]
  nlinarith only [he]

theorem finite_search_bound (qs : List (Finset (Fin h))) {b : ℕ} (hb : 0 < b)
    (hf : Fresh univ qs) (hv : volume qs = h)
    (hs : ∀ q ∈ qs, (q.card : ℝ) ≤ (h:ℝ)/b+1)
    (mark : Fin h → Bool) (target : Fin h) (ht : mark target = true) :
    (∑ w : Fin h, (volume (visited mark w qs) : ℝ)) / h ≤
      (h:ℝ)*(b+1)/(2*b)+1/2 := by
  have hp : (0:ℝ)<h := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne h))
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  have he := energy_le_size qs _ hs
  rw [hv] at he
  calc
    _ ≤ (∑ w : Fin h, (firstHitCost (position target w) qs : ℝ)) / h := by
      apply div_le_div_of_nonneg_right _ hp.le
      apply sum_le_sum
      intro w _
      exact_mod_cast volume_visited_le ht w qs
    _ = _ := target_batch_mean qs target hf hv
    _ ≤ (h:ℝ)*(b+1)/(2*b)+1/2 := by
      have hterm : energy qs / (2*(h:ℝ)) ≤ ((h:ℝ)/b+1)/2 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
      have hre : (h:ℝ)/2 + ((h:ℝ)/b+1)/2 = (h:ℝ)*(b+1)/(2*b)+1/2 := by
        field_simp
        ring
      linarith

#print axioms target_batch_mean
#print axioms finite_search_bound
end Paper01.Graph.ExceptionUpper


