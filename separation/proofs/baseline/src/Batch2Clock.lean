import Batch2Posterior

/-! A concrete stopping schedule. Slots beyond the end of a block are padded
with the terminal posterior of that block. A union flag consumes one unit
of capacity even when both players experience a delay on the same step. -/
namespace Batch2.Clock
open Finset Real
open scoped Classical
noncomputable section

variable {T B K : ℕ}

def totalFlag (d : ℕ → ℕ) (t : ℕ) := ∑ i ∈ range t, d i
def close (T B K : ℕ) (d : ℕ → ℕ) (a t : ℕ) :=
  a ≤ t ∧ (T ≤ t ∨ a+B ≤ t ∨ totalFlag d a + K ≤ totalFlag d t)
theorem eventually_close (T B K : ℕ) (d : ℕ → ℕ) (a : ℕ) :
    ∃ t, close T B K d a t := ⟨T+a,by unfold close; omega⟩

def last (T B K : ℕ) (d : ℕ → ℕ) (a : ℕ) :=
  Nat.find (eventually_close T B K d a)
def start (T B K : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => last T B K d (start T B K d b)
def slot (T B K : ℕ) (d : ℕ → ℕ) (b j : ℕ) :=
  min (start T B K d b + j) (start T B K d (b+1))

theorem last_spec (d : ℕ → ℕ) (a : ℕ) :
    close T B K d a (last T B K d a) := Nat.find_spec _
theorem last_min {d : ℕ → ℕ} {a t : ℕ} (h : close T B K d a t) :
    last T B K d a ≤ t := Nat.find_min' _ h

theorem mono (T B K : ℕ) (d : ℕ → ℕ) : Monotone (start T B K d) :=
  monotone_nat_of_le_succ fun _ => (last_spec _ _).1

theorem horizon (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) : start T B K d b ≤ T := by
  induction b with
  | zero => simp [start]
  | succ b ih => exact last_min ⟨ih,Or.inl le_rfl⟩

theorem length (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) :
    start T B K d (b+1) ≤ start T B K d b + B :=
  last_min ⟨Nat.le_add_right _ _,Or.inr (Or.inl le_rfl)⟩

theorem strict (hB : 0 < B) (hK : 0 < K) (d : ℕ → ℕ) (b : ℕ)
    (h : start T B K d b < T) :
    start T B K d b < start T B K d (b+1) := by
  have s : close T B K d (start T B K d b) (start T B K d (b+1)) := last_spec _ _
  apply lt_of_le_of_ne s.1
  intro eq
  rw [← eq] at s
  unfold close at s
  omega

theorem finish (T : ℕ) (hB : 0 < B) (hK : 0 < K) (d : ℕ → ℕ) :
    start T B K d T = T := by
  have e (b : ℕ) : min b T ≤ start T B K d b := by
    induction b with
    | zero => simp
    | succ b ih =>
      by_cases h : start T B K d b < T
      · have := strict hB hK d b h;omega
      · have hh : start T B K d b ≤ start T B K d (b+1) := mono T B K d (Nat.le_succ b);omega
  exact le_antisymm (horizon _ _ _ _ _) (by simpa using e T)

theorem capped (T B K : ℕ) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (b : ℕ) :
    totalFlag d (start T B K d (b+1)) ≤ totalFlag d (start T B K d b) + K := by
  let a := start T B K d b
  let e := start T B K d (b+1)
  change totalFlag d e ≤ totalFlag d a + K
  have he : a ≤ e := mono _ _ _ _ (Nat.le_succ b)
  rcases he.eq_or_lt with h|h
  · rw [h];omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have miss : totalFlag d u < totalFlag d a + K := by
    by_contra! bad
    have le : e ≤ u := last_min (show close T B K d a u from
      ⟨by omega,Or.inr (Or.inr bad)⟩)
    omega
  have step : totalFlag d (u+1) = totalFlag d u + d u := sum_range_succ _ _
  rw [hu,step]
  have := hd u
  omega

theorem begin_slot (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) :
    slot T B K d b 0 = start T B K d b := by
  rw [slot,add_zero,min_eq_left (mono T B K d (Nat.le_succ b))]
theorem end_slot (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) :
    slot T B K d b B = start T B K d (b+1) := min_eq_right (length _ _ _ _ _)
theorem slot_mono (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) : Monotone (slot T B K d b) :=
  fun _ _ e => min_le_min (Nat.add_le_add_left e _) le_rfl

theorem slot_sum (T B K : ℕ) (d : ℕ → ℕ) (b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range B, if slot T B K d b j < start T B K d (b+1)
      then f (slot T B K d b j) else 0) =
      (∑ t ∈ range (start T B K d (b+1)), f t) - ∑ t ∈ range (start T B K d b), f t := by
  let S (j : ℕ) := ∑ t ∈ range (slot T B K d b j), f t
  have eq (j : ℕ) : (if slot T B K d b j < start T B K d (b+1)
      then f (slot T B K d b j) else 0) = S (j+1) - S j := by
    unfold S
    split
    · rename_i lt
      have h : slot T B K d b (j+1) = slot T B K d b j + 1 := by
        unfold slot at *;omega
      rw [h,sum_range_succ];ring
    · rename_i ge
      have h : slot T B K d b (j+1) = slot T B K d b j := by unfold slot at *;omega
      rw [h,sub_self]
  simp only [eq]
  rw [sum_range_sub]
  simp only [S,begin_slot,end_slot]

theorem cover (T : ℕ) (hB : 0 < B) (hK : 0 < K) (d : ℕ → ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ range T, f t = ∑ b ∈ range T, ∑ j ∈ range B,
      if slot T B K d b j < start T B K d (b+1) then f (slot T B K d b j) else 0 := by
  simp only [slot_sum]
  rw [sum_range_sub (fun b => ∑ t ∈ range (start T B K d b), f t)]
  rw [finish T hB hK]
  simp [start]

def used (T B K : ℕ) (d : ℕ → ℕ) :=
  ∑ b ∈ range T, if start T B K d b < T then (1:ℝ) else 0

theorem used_bound (T : ℕ) (hB : 0 < B) (hK : 0 < K) (d : ℕ → ℕ) :
    used T B K d ≤ 1 + (T:ℝ)/B + (totalFlag d T:ℝ)/K := by
  let A := start T B K d
  let V (b : ℕ) := (A b:ℝ)/B + (totalFlag d (A b):ℝ)/K
  have hB' : 0 < (B:ℝ) := by positivity
  have hK' : 0 < (K:ℝ) := by positivity
  have step (b : ℕ) :
      (if A (b+1)<T then (1:ℝ) else 0) ≤ V (b+1)-V b := by
    have cert : close T B K d (A b) (A (b+1)) := last_spec _ _
    have x := cert.1
    have y : totalFlag d (A b) ≤ totalFlag d (A (b+1)) :=
      sum_le_sum_of_subset (range_mono x)
    have l : (A b:ℝ)/B ≤ (A (b+1):ℝ)/B :=
      div_le_div_of_nonneg_right (by exact_mod_cast x) hB'.le
    have r : (totalFlag d (A b):ℝ)/K ≤ (totalFlag d (A (b+1)):ℝ)/K :=
      div_le_div_of_nonneg_right (by exact_mod_cast y) hK'.le
    unfold V
    split
    · rename_i live
      rcases cert.2 with bad|len|many
      · omega
      · have e : (A b:ℝ)/B + 1 ≤ (A (b+1):ℝ)/B := by
          rw [← div_self hB'.ne',← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast len) hB'.le
        linarith
      · have e : (totalFlag d (A b):ℝ)/K + 1 ≤ (totalFlag d (A (b+1)):ℝ)/K := by
          rw [← div_self hK'.ne',← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast many) hK'.le
        linarith
    · linarith
  have bnd := sum_le_sum (s:=range T) (fun b _ => step b)
  rw [sum_range_sub] at bnd
  let f (b : ℕ) := if A b < T then (1:ℝ) else 0
  have tel := sum_range_sub (fun b => f b) T
  rw [sum_sub_distrib] at tel
  have f0 : f 0 ≤ 1 := by unfold f;split <;> norm_num
  have fT : 0 ≤ f T := by unfold f;split <;> norm_num
  change (∑ b ∈ range T, f (b+1)) ≤ _ at bnd
  have e0 : V 0 = 0 := by simp [V,A,start,totalFlag]
  have eT : V T = (T:ℝ)/B + (totalFlag d T:ℝ)/K := by unfold V A;rw [finish T hB hK]
  change (∑ b ∈ range T, f b) ≤ _
  linarith

#print axioms capped
#print axioms cover
#print axioms used_bound
end
end Batch2.Clock

