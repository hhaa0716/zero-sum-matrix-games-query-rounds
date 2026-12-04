import Mathlib

/-! Nonnegative normalized weights for the endpoint game. Rows minimize
bounded losses and columns maximize them. Histories store the latest play first. -/
namespace Paper01.GapEnd
noncomputable section
open Finset
abbrev Board (n : ℕ) := Fin n → Fin n → ℝ
abbrev Hist (n : ℕ) := List (Fin n × Fin n)
variable {n : ℕ}

def rowScore (A : Board n) (h : Hist n) (i : Fin n) : ℝ := (h.map fun ij => A i ij.2).sum
def colScore (A : Board n) (h : Hist n) (j : Fin n) : ℝ := (h.map fun ij => A ij.1 j).sum
def w (A : Board n) (t : ℝ) (h : Hist n) (i : Fin n) : ℝ :=
  Real.exp (Real.log (1-t) * rowScore A h i)
def z (A : Board n) (t : ℝ) (h : Hist n) (j : Fin n) : ℝ :=
  Real.exp (Real.log (1+t) * colScore A h j)
def ws (A : Board n) (t : ℝ) (h : Hist n) : ℝ := ∑ i, w A t h i
def zs (A : Board n) (t : ℝ) (h : Hist n) : ℝ := ∑ j, z A t h j
def phi (A : Board n) (t : ℝ) (h : Hist n) : ℝ := ws A t h * zs A t h
def rowP (A : Board n) (t : ℝ) (h : Hist n) (i : Fin n) : ℝ := w A t h i / ws A t h
def colP (A : Board n) (t : ℝ) (h : Hist n) (j : Fin n) : ℝ := z A t h j / zs A t h

theorem w_pos (A : Board n) (t : ℝ) (h : Hist n) (i : Fin n) : 0 < w A t h i :=
  Real.exp_pos _
theorem z_pos (A : Board n) (t : ℝ) (h : Hist n) (j : Fin n) : 0 < z A t h j :=
  Real.exp_pos _
theorem ws_pos [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) : 0 < ws A t h :=
  sum_pos (fun i _ => w_pos A t h i) univ_nonempty
theorem zs_pos [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) : 0 < zs A t h :=
  sum_pos (fun j _ => z_pos A t h j) univ_nonempty
theorem rowP_pos [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) (i : Fin n) : 0 < rowP A t h i :=
  div_pos (w_pos A t h i) (ws_pos A t h)
theorem colP_pos [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) (j : Fin n) : 0 < colP A t h j :=
  div_pos (z_pos A t h j) (zs_pos A t h)
theorem rowP_sum [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) : ∑ i, rowP A t h i = 1 := by
  simp only [rowP, ← sum_div]; exact div_self (ws_pos A t h).ne'
theorem colP_sum [NeZero n] (A : Board n) (t : ℝ) (h : Hist n) : ∑ j, colP A t h j = 1 := by
  simp only [colP, ← sum_div]; exact div_self (zs_pos A t h).ne'

theorem w_cons (A : Board n) (t : ℝ) (h : Hist n) (i j k : Fin n) :
    w A t ((i,j)::h) k = w A t h k * Real.exp (Real.log (1-t) * A k j) := by
  simp only [w,rowScore,List.map_cons,List.sum_cons,mul_add,Real.exp_add]
  ring
theorem z_cons (A : Board n) (t : ℝ) (h : Hist n) (i j k : Fin n) :
    z A t ((i,j)::h) k = z A t h k * Real.exp (Real.log (1+t) * A i k) := by
  simp only [z,colScore,List.map_cons,List.sum_cons,mul_add,Real.exp_add]
  ring
@[simp] theorem ws_nil (A : Board n) (t : ℝ) : ws A t [] = n := by simp [ws,w,rowScore]
@[simp] theorem zs_nil (A : Board n) (t : ℝ) : zs A t [] = n := by simp [zs,z,colScore]
theorem phi_nil (A : Board n) (t : ℝ) : phi A t [] = (n:ℝ)^2 := by simp [phi,pow_two]

def step (A : Board n) (t : ℝ) (h : Hist n) (f : Hist n → ℝ) : ℝ :=
  ∑ i, rowP A t h i * ∑ j, colP A t h j * f ((i,j)::h)
def ev (A : Board n) (t : ℝ) (T : ℕ) (h : Hist n) (f : Hist n → ℝ) : ℝ :=
  match T with
  | 0 => f h
  | k+1 => step A t h (fun h' => ev A t k h' f)

end
end Paper01.GapEnd
