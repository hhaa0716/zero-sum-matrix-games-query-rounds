import CrossRun
import CrossCells

/-! The alternating rectangle/line schedule on rational payoff oracles. The
last batch is a rectangle, so the last phase's violating lines are never read. -/
namespace BinaryReduction.CrossPlan

open Finset CrossHistory CrossRun CrossCompress
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Oracle (n : ℕ) := Cell n → ℚ

def pay {n : ℕ} (A : Oracle n) (i j : Fin n) : ℝ := max 0 (min 1 (A (i,j) : ℝ))

theorem pay_range {n : ℕ} (A : Oracle n) (i j : Fin n) : pay A i j ∈ Set.Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem pay_eq {n : ℕ} (A : Oracle n) (hA : ∀ p, A p ∈ Set.Icc (0:ℚ) 1) :
    pay A = fun i j => (A (i,j) : ℝ) := by
  funext i j
  have h0 : (0 : ℝ) ≤ A (i,j) := by exact_mod_cast (hA (i,j)).1
  have h1 : (A (i,j) : ℝ) ≤ 1 := by exact_mod_cast (hA (i,j)).2
  simp [pay, min_eq_right h1, max_eq_right h0]

variable {n m : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ) (r c : Fin m → Fin n)

def state (A : Oracle n) (t : ℕ) : Sides n :=
  ideal (pay A) δ (seed r c) (select (pay A) (pay_range A) hδ) t

def tupleAt (A : Oracle n) (t : ℕ) : Tuple n (supportSize n δ) :=
  pick (pay A) (pay_range A) hδ (state hδ r c A t)

def stream (A : Oracle n) (N : ℕ) (t : Fin (N+1)) : Phase (Fin n) (Fin n) :=
  phaseAt (pay A) δ (seed r c) (select (pay A) (pay_range A) hδ) t

def cells (A : Oracle n) (u : ℕ) : Finset (Cell n) :=
  let t := u/2
  if u%2=0 then (state hδ r c A t).rows ×ˢ (state hδ r c A t).cols
  else CrossCells.cross (univ.image (tupleAt hδ r c A t).a) (univ.image (tupleAt hδ r c A t).b)

theorem cells_even (A : Oracle n) (t : ℕ) :
    cells hδ r c A (2*t) = (state hδ r c A t).rows ×ˢ (state hδ r c A t).cols := by
  simp [cells]

theorem cells_odd (A : Oracle n) (t : ℕ) : cells hδ r c A (2*t+1) =
    CrossCells.cross (univ.image (tupleAt hδ r c A t).a) (univ.image (tupleAt hδ r c A t).b) := by
  have he : (2*t+1)%2 = 1 := by omega
  have hd : (2*t+1)/2 = t := by omega
  simp [cells, he, hd]

end
end BinaryReduction.CrossPlan
