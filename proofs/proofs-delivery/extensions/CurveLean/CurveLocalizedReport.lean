import DiagWindowDecode
import FrontHistory

/-! A localized threshold grid whose endpoint replies are actual certificates.
Running the pilot at half the width of the fine window forces the left
endpoint to certify a row and the right endpoint a column. Reading the first
column certificate and its predecessor gives a single full-gap and value
report, even when the intermediate replies are not monotone. -/
namespace Paper01.CurveLocalizedReport
open Upper.IntervalSolver
noncomputable section
variable {n : ℕ} [NeZero n]

private def column : Reply (Fin n) (Fin n) → Prop
  | .inl _ => False
  | .inr _ => True

private def atIndex {M : ℕ} (r : Fin (M+1) → Reply (Fin n) (Fin n)) (j : ℕ) :=
  r ⟨min j M,by omega⟩

private def firstCol {M : ℕ} (r : Fin (M+1) → Reply (Fin n) (Fin n)) : ℕ := by
  classical
  exact if h : ∃ j, j≤M ∧ column (atIndex r j) then Nat.find h else 0

private def row : Reply (Fin n) (Fin n) → Mix (Fin n)
  | .inl x => x
  | .inr _ => FrontHistory.pure n

private def col : Reply (Fin n) (Fin n) → Mix (Fin n)
  | .inr y => y
  | .inl _ => FrontHistory.pure n

def finish (c w e : ℝ) (M : ℕ) (r : Fin (M+1) → Reply (Fin n) (Fin n)) :
    State (Fin n) (Fin n) :=
  let j := firstCol r
  ⟨c-w/2+((j-1:ℕ):ℝ)*(w/M)-e, c-w/2+(j:ℝ)*(w/M)+e,
    row (atIndex r (j-1)), col (atIndex r j)⟩

theorem correct (A : Fin n → Fin n → ℝ) (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (c w e s : ℝ) (M : ℕ) (hM : 0<M) (hmargin : e<w/4)
    (hprec : w/(M:ℝ)+2*e ≤ s) (coarse : |c-gameValue A| ≤ w/4)
    (r : Fin (M+1) → Reply (Fin n) (Fin n))
    (ok : ∀ i, FrontGrid.Good A (DiagWindowDecode.grid (c-w/2) (c+w/2) M i) e (r i)) :
    let b := finish c w e M r
    fullGap A b.row b.col ≤ s ∧ |midpoint b-gameValue A| ≤ s/2 := by
  classical
  have init := sound_initial bounded (FrontHistory.pure n) (FrontHistory.pure n)
  have coarse' := abs_le.mp coarse
  have good (j : ℕ) (hj : j≤M) :
      FrontGrid.Good A (c-w/2+(j:ℝ)*(w/M)) e (atIndex r j) := by
    have h := ok ⟨min j M,by omega⟩
    simpa [atIndex,DiagWindowDecode.grid,min_eq_left hj,
      show c+w/2-(c-w/2) = w by ring] using h
  have h0 : ¬column (atIndex r 0) := by
    have g := good 0 (Nat.zero_le M)
    cases h : atIndex r 0 with
    | inl x => simp [column]
    | inr y =>
      rw [h] at g
      have cert := (bounds_value init.1 g).2
      simp only [Nat.cast_zero,zero_mul,add_zero] at cert
      linarith only [coarse'.2, hmargin, cert]
  have hlast : column (atIndex r M) := by
    have g := good M le_rfl
    cases h : atIndex r M with
    | inr y => trivial
    | inl x =>
      rw [h] at g
      have cert := (bounds_value g init.2).1
      have cancel : (M:ℝ)*(w/M) = w := by
        field_simp [show (M:ℝ)≠0 by exact_mod_cast hM.ne']
      rw [cancel] at cert
      exact False.elim (by linarith only [coarse'.1,hmargin,cert])
  let j := firstCol r
  have existsCol : ∃ k, k≤M ∧ column (atIndex r k) := ⟨M,le_rfl,hlast⟩
  have jeq : j = Nat.find existsCol := by simp only [j,firstCol,dif_pos existsCol]
  have spec : j≤M ∧ column (atIndex r j) := jeq ▸ Nat.find_spec existsCol
  have jp : 0 < j := by
    by_contra! hj
    have zero : j=0 := by omega
    exact h0 (zero ▸ spec.2)
  have prev : ¬column (atIndex r (j-1)) := by
    intro h
    have early : j-1 < Nat.find existsCol := by omega
    exact (Nat.find_min existsCol early) ⟨by omega,h⟩
  have left := good (j-1) (by omega)
  have right := good j spec.1
  apply output_guarantee
  · change lower A (row (atIndex r (j-1))) _ ∧ upper A (col (atIndex r j)) _
    constructor
    · cases h : atIndex r (j-1) with
      | inl x => rw [h] at left; exact left
      | inr y => exact False.elim (prev (by rw [h]; trivial))
    · cases h : atIndex r j with
      | inl x => exact False.elim (by have t := spec.2; rw [h] at t; exact t)
      | inr y => rw [h] at right; exact right
  · change (c-w/2+(j:ℝ)*(w/M)+e) - (c-w/2+((j-1:ℕ):ℝ)*(w/M)-e) ≤ s
    rw [Nat.cast_sub jp,Nat.cast_one]
    linarith only [hprec]

#print axioms correct
end
end Paper01.CurveLocalizedReport
