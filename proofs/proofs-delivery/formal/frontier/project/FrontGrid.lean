import IntervalSolver
import Mathlib.Tactic.Positivity

/-! Independent threshold trials can share every physical query batch. Their
successful side may vary arbitrarily with the grid index. Choosing the first
column certificate and its row predecessor produces a joint certificate. -/
namespace Paper01.FrontGrid

open Paper01.Upper.IntervalSolver
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def Good (A : I → J → ℝ) (v e : ℝ) : Reply I J → Prop
  | .inl x => lower A x (v-e)
  | .inr y => upper A y (v+e)

private def extended (M : ℕ) (r : Fin (M+1) → Reply I J)
    (x : Mix I) (y : Mix J) (j : ℕ) : Reply I J :=
  if j=0 then .inl x else if hj : j<M then r ⟨j,by omega⟩ else .inr y

private def IsCol : Reply I J → Prop
  | .inl _ => False
  | .inr _ => True

private def cut (M : ℕ) (r : Fin (M+1) → Reply I J) (x : Mix I) (y : Mix J) : ℕ := by
  classical
  exact Nat.find (show ∃ j, IsCol (extended M r x y j) from
    ⟨M+1,by simp [extended,IsCol]⟩)

private theorem cut_spec (M : ℕ) (hM : 0<M) (r : Fin (M+1) → Reply I J)
    (x : Mix I) (y : Mix J) :
    let c := cut M r x y
    0 < c ∧ c ≤ M ∧ IsCol (extended M r x y c) ∧ ¬IsCol (extended M r x y (c-1)) := by
  classical
  let P (j : ℕ) := IsCol (extended M r x y j)
  have ex : ∃ j, P j := ⟨M,by simp [P,extended,hM.ne',IsCol]⟩
  change 0<Nat.find ex ∧ Nat.find ex≤M ∧ P (Nat.find ex) ∧ ¬P (Nat.find ex-1)
  have hp := Nat.find_spec ex
  have h0 : ¬ P 0 := by simp [P,extended,IsCol]
  have pos : 0<Nat.find ex := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hp))
  exact ⟨pos, Nat.find_min' ex (by simp [P,extended,hM.ne',IsCol]), hp,
    Nat.find_min ex (by omega)⟩

private def asRow (x : Mix I) : Reply I J → Mix I
  | .inl x' => x'
  | .inr _ => x

private def asCol (y : Mix J) : Reply I J → Mix J
  | .inr y' => y'
  | .inl _ => y

def finish (M : ℕ) (e : ℝ) (r : Fin (M+1) → Reply I J)
    (x : Mix I) (y : Mix J) : State I J :=
  let c := cut M r x y
  ⟨((c-1 : ℕ):ℝ)/M-e, (c:ℝ)/M+e,
    asRow x (extended M r x y (c-1)), asCol y (extended M r x y c)⟩

private theorem extended_good {A : I → J → ℝ} (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    {M : ℕ} (hM : 0<M) {e : ℝ} (he : 0≤e) (r : Fin (M+1) → Reply I J)
    (ok : ∀ j, Good A ((j.val:ℝ)/M) e (r j)) (x : Mix I) (y : Mix J) {j : ℕ}
    (hj : j≤M) : Good A ((j:ℝ)/M) e (extended M r x y j) := by
  have hxy := sound_initial bounded x y
  by_cases h0 : j=0
  · subst j
    simp only [extended,Good,Nat.cast_zero,zero_div,zero_sub]
    intro z
    exact (neg_nonpos.mpr he).trans (hxy.1 z)
  by_cases h : j<M
  · simpa [extended,h0,h] using ok ⟨j,by omega⟩
  have eqj : j=M := by omega
  subst j
  have hn : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  simp only [extended,if_neg h0,dif_neg h,Good,div_self hn]
  intro z
  exact (hxy.2 z).trans (le_add_of_nonneg_right he)

theorem finish_correct [Nonempty I] [Nonempty J] {A : I → J → ℝ}
    (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) {M : ℕ} (hM : 0<M)
    {e s : ℝ} (he : 0≤e) (precision : 1/(M:ℝ)+2*e ≤ s)
    (r : Fin (M+1) → Reply I J) (ok : ∀ j, Good A ((j.val:ℝ)/M) e (r j))
    (x : Mix I) (y : Mix J) :
    let b := finish M e r x y
    fullGap A b.row b.col ≤ s ∧ |midpoint b-gameValue A| ≤ s/2 := by
  let c := cut M r x y
  obtain ⟨hc,hle,right,left⟩ := cut_spec M hM r x y
  have left_ok := extended_good bounded hM he r ok x y (show c-1≤M by change cut M r x y - 1 ≤ M; omega)
  have right_ok := extended_good bounded hM he r ok x y hle
  change ¬ IsCol (extended M r x y (c-1)) at left
  change IsCol (extended M r x y c) at right
  change Good A ((c:ℝ)/M) e (extended M r x y c) at right_ok
  apply output_guarantee
  · change lower A (asRow x (extended M r x y (c-1))) _ ∧
        upper A (asCol y (extended M r x y c)) _
    constructor
    · cases h : extended M r x y (c-1) with
      | inl z => rw [h] at left_ok; exact left_ok
      | inr z => exact False.elim (left (by rw [h]; trivial))
    · cases h : extended M r x y c with
      | inl z => exact False.elim (by rw [h] at right; exact right)
      | inr z => rw [h] at right_ok; exact right_ok
  · change (c:ℝ)/M+e-(((c-1:ℕ):ℝ)/M-e) ≤ s
    have hc' : 1≤c := hc
    rw [Nat.cast_sub hc',Nat.cast_one,sub_div]
    linarith

end
end Paper01.FrontGrid
