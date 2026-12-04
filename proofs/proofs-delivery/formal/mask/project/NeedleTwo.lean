import AdaptiveTranscript
import NeedleBoard

/-! A deterministic two-batch query rule for the promised one-hole family. -/
namespace Paper01.NeedleTwo
open Adaptive
noncomputable section
open scoped Classical

variable {n : ℕ}
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Cell n → ℚ
abbrev History (n : ℕ) := Transcript (Cell n) ℚ

def anchorLine (R : Finset (Fin n)) (a : Fin n) : List (Cell n) :=
  R.toList.map (fun r => (r,a))

def outsideLine (C : Finset (Fin n)) (r : Fin n) : List (Cell n) :=
  C.toList.map (fun c => (r,c))

def picked (a : Fin n) (h : History n) : Fin n :=
  if ex : ∃ r, ((r,a),(1:ℚ)) ∈ h.headD [] then Classical.choose ex else a

def rule (R C : Finset (Fin n)) (a : Fin n) : Rule (Cell n) ℚ
  | 0, _ => anchorLine R a
  | 1, h => outsideLine C (picked a h)
  | _+2, _ => []

def observe (R C : Finset (Fin n)) (a : Fin n) (A : Board n) (t : ℕ) :=
  run (rule R C a) (fun _ => A) t

def decode (b : ℝ) (h : History n) : ℝ :=
  if ∃ z : Cell n, (z,(0:ℚ)) ∈ h.headD [] then 1-b else 1

private theorem anchor_mem (R C : Finset (Fin n)) (a r : Fin n) (A : Board n) :
    ((r,a),(1:ℚ)) ∈ (observe R C a A 1).headD [] ↔ r ∈ R ∧ A (r,a) = 1 := by
  simp [observe, run, rule, anchorLine, List.mem_map]

theorem picked_eq (R C : Finset (Fin n)) (a i : Fin n) (A : Board n)
    (hi : i ∈ R) (hanchor : ∀ r ∈ R, A (r,a) = 1 ↔ r = i) :
    picked a (observe R C a A 1) = i := by
  have ex : ∃ r, ((r,a),(1:ℚ)) ∈ (observe R C a A 1).headD [] :=
    ⟨i,(anchor_mem _ _ _ _ _).2 ⟨hi,(hanchor _ hi).2 rfl⟩⟩
  rw [picked,dif_pos ex]
  obtain ⟨hr,hv⟩ := (anchor_mem _ _ _ _ _).1 (Classical.choose_spec ex)
  exact (hanchor _ hr).1 hv

private theorem zero_output_iff (R C : Finset (Fin n)) (a i : Fin n) (A : Board n)
    (hi : i ∈ R) (hanchor : ∀ r ∈ R, A (r,a) = 1 ↔ r = i) :
    (∃ z : Cell n, (z,(0:ℚ)) ∈ (observe R C a A 2).headD []) ↔
      ∃ c ∈ C, A (i,c) = 0 := by
  change (∃ z, (z,(0:ℚ)) ∈ ((outsideLine C (picked a (observe R C a A 1))).map
    (fun q => (q,A q)))) ↔ _
  rw [picked_eq R C a i A hi hanchor]
  simp [outsideLine,List.mem_map]

theorem reads (R C : Finset (Fin n)) (a : Fin n) (A : Board n) :
    queryCount (observe R C a A 2) = R.card + C.card := by
  simp [observe,run,rule,queryCount,anchorLine,outsideLine,Nat.add_comm]

theorem two_batches (R C : Finset (Fin n)) (a i : Fin n) (A : Board n) (b : ℝ)
    (hi : i ∈ R) (hanchor : ∀ r ∈ R, A (r,a) = 1 ↔ r = i) :
    decode b (observe R C a A 2) = (if ∃ c ∈ C, A (i,c) = 0 then 1-b else 1) ∧
      queryCount (observe R C a A 2) = R.card + C.card := by
  exact ⟨by simp only [decode,zero_output_iff R C a i A hi hanchor],reads R C a A⟩

#print axioms two_batches

theorem strong_weak (R C : Finset (Fin n)) (a i j : Fin n) (b : ℝ)
    (hi : i ∈ R) (hj : j ∈ C) (ha : a ∉ C) :
    decode b (observe R C a (NeedleValue.strong i) 2) = 1 ∧
    decode b (observe R C a (NeedleValue.weak i j) 2) = 1-b ∧
    ∀ A : Board n, queryCount (observe R C a A 2) = R.card+C.card := by
  have hne : a ≠ j := fun h => ha (h ▸ hj)
  have s := (two_batches R C a i (NeedleValue.strong i) b hi (by
    intro r _; simp [NeedleValue.strong])).1
  have w := (two_batches R C a i (NeedleValue.weak i j) b hi (by
    intro r _; simp [NeedleValue.weak,hne])).1
  exact ⟨by simpa [NeedleValue.strong] using s,
         by simpa [NeedleValue.weak,hj] using w, reads R C a⟩

#print axioms strong_weak
end
end Paper01.NeedleTwo
