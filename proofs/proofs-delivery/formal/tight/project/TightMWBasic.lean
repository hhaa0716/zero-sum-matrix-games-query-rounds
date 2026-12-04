import Mathlib

namespace Paper01.TightMW
noncomputable section
open Finset
abbrev Board (n : ℕ) := Fin n → Fin n → Bool
abbrev Hist (n : ℕ) := List (Fin n × Fin n)
variable {n : ℕ}

def rowScore (A : Board n) (h : Hist n) (i : Fin n) : ℕ :=
  h.countP fun ij => A i ij.2

def colScore (A : Board n) (h : Hist n) (j : Fin n) : ℕ :=
  h.countP fun ij => !(A ij.1 j)

def w (A : Board n) (η : ℝ) (h : Hist n) (i : Fin n) : ℝ := (1+η)^rowScore A h i
def z (A : Board n) (η : ℝ) (h : Hist n) (j : Fin n) : ℝ := (1+η)^colScore A h j
def ws (A : Board n) (η : ℝ) (h : Hist n) : ℝ := ∑ i, w A η h i
def zs (A : Board n) (η : ℝ) (h : Hist n) : ℝ := ∑ j, z A η h j
def phi (A : Board n) (η : ℝ) (h : Hist n) : ℝ := ws A η h * zs A η h
def rowP (A : Board n) (η : ℝ) (h : Hist n) (i : Fin n) : ℝ := w A η h i / ws A η h
def colP (A : Board n) (η : ℝ) (h : Hist n) (j : Fin n) : ℝ := z A η h j / zs A η h

theorem w_pos (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) (i : Fin n) : 0 < w A η h i :=
  pow_pos (by linarith) _
theorem z_pos (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) (j : Fin n) : 0 < z A η h j :=
  pow_pos (by linarith) _
theorem ws_pos [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) : 0 < ws A η h :=
  Finset.sum_pos (fun i _ => w_pos A he h i) Finset.univ_nonempty
theorem zs_pos [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) : 0 < zs A η h :=
  Finset.sum_pos (fun j _ => z_pos A he h j) Finset.univ_nonempty
theorem rowP_pos [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) (i : Fin n) :
    0 < rowP A η h i := div_pos (w_pos A he h i) (ws_pos A he h)
theorem colP_pos [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) (j : Fin n) :
    0 < colP A η h j := div_pos (z_pos A he h j) (zs_pos A he h)
theorem rowP_sum [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) :
    ∑ i, rowP A η h i = 1 := by
  simp only [rowP, ← Finset.sum_div]
  exact div_self (ws_pos A he h).ne'
theorem colP_sum [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) :
    ∑ j, colP A η h j = 1 := by
  simp only [colP, ← Finset.sum_div]
  exact div_self (zs_pos A he h).ne'

def step (A : Board n) (η : ℝ) (h : Hist n) (f : Hist n → ℝ) : ℝ :=
  ∑ i, rowP A η h i * ∑ j, colP A η h j * f ((i,j)::h)

def ev (A : Board n) (η : ℝ) (t : ℕ) (h : Hist n) (f : Hist n → ℝ) : ℝ :=
  match t with
  | 0 => f h
  | t+1 => step A η h (fun h' => ev A η t h' f)

@[simp] theorem rowScore_cons (A : Board n) (h : Hist n) (v : Fin n × Fin n) (i : Fin n) :
    rowScore A (v::h) i = rowScore A h i + (if A i v.2 then 1 else 0) := by
  by_cases b : A i v.2 <;> simp [rowScore,b, Nat.add_comm]
@[simp] theorem colScore_cons (A : Board n) (h : Hist n) (v : Fin n × Fin n) (j : Fin n) :
    colScore A (v::h) j = colScore A h j + (if A v.1 j then 0 else 1) := by
  by_cases b : A v.1 j <;> simp [colScore,b, Nat.add_comm]

end
end Paper01.TightMW
