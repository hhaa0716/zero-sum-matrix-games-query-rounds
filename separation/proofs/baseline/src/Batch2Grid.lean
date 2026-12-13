import Batch2Program

namespace Batch2
open BinaryReduction.FrontTwoBatch
noncomputable section
variable {n B J : ℕ} {S M O : Type}

abbrev Grid (n J : ℕ) := Cell n → Fin (J+1)

def board (I : Grid n J) : Board n := fun c => (I c).val / (J:ℚ)
def snap (J : ℕ) (a : ℚ) : Fin (J+1) :=
  ⟨min J ⌊(J:ℝ)*a⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩
def scale (J : ℕ) (a : ℚ) := (snap J a).val / (J:ℚ)
def grid (J : ℕ) (A : Board n) : Grid n J := fun c => snap J (A c)

theorem approx (hJ : 0 < J) {A : Board n} (h : ∀ c, A c ∈ Set.Icc (0:ℚ) 1) (i j : Fin n) :
    realGame (board (grid J A)) i j ≤ realGame A i j ∧
    realGame A i j ≤ realGame (board (grid J A)) i j + 1/J := by
  let y : ℝ := A (i,j)
  have hy : y ∈ Set.Icc (0:ℝ) 1 := by
    unfold y
    exact ⟨by exact_mod_cast (h (i,j)).1,by exact_mod_cast (h (i,j)).2⟩
  have le : ⌊(J:ℝ)*y⌋₊ ≤ J := Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) hy.2)
  have e : realGame (board (grid J A)) i j = (⌊(J:ℝ)*y⌋₊:ℝ) / J := by
    change ((((min J ⌊(J:ℝ)*y⌋₊ : ℕ) : ℚ) / J : ℚ) : ℝ) = _
    rw [min_eq_right le]
    simp
  rw [e]
  change _ ≤ y ∧ y ≤ _
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm y (J:ℝ)]
    exact Nat.floor_le (mul_nonneg (by positivity) hy.1)
  · rw [← add_div,le_div_iff₀ (by positivity),mul_comm y (J:ℝ)]
    exact (Nat.lt_floor_add_one _).le

namespace Machine
variable (C : Machine n B S M O)

def localMap (f : ℚ → ℚ) : Machine n B S M O where
  initial := C.initial
  propose := C.propose
  play t s x y := C.play t s (fun i j => f (x i j)) (fun i j => f (y i j))
  deferred := C.deferred
  reveal t m x y := C.reveal t m (fun i j => f (x i j)) (fun i j => f (y i j))
  decode := C.decode

theorem execute_map (f : ℚ → ℚ) (A : Board n) (m : ℕ) :
    (C.localMap f).execute A m = C.execute (fun c => f (A c)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [execute,ih,execute];rfl

theorem result_grid (J : ℕ) (A : Board n) (m : ℕ) :
    (C.localMap (scale J)).result m A = C.result m (board (grid J A)) := by
  unfold result
  rw [execute_map]
  rfl

#print axioms execute_map
#print axioms result_grid
end Machine
#print axioms approx
end
end Batch2

