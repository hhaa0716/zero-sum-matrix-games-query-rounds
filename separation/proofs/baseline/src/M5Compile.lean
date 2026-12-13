import M5Common

namespace Review
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Batch2 Complexity Thin Finset
open BinaryReduction.FrontTwoBatch (Board)
open scoped Classical
noncomputable section
variable {n J r : ℕ} {X : Type} {q e δ s : ℝ}

variable [NeZero n]

theorem stable {A B : Fin n → Fin n → ℝ}
    (hab : ∀ i j, B i j ≤ A i j ∧ A i j ≤ B i j + e)
    {z : ℝ} (hz : |z - gameValue B| ≤ δ) (he : δ+e ≤ s) :
    |z-gameValue A| ≤ s := by
  let g := restricted (fun j i => B i j)
  let b : Answer n := ⟨g.w,g.w,g.p,g.q⟩
  have f : sound B b := ⟨g.low,g.high⟩
  have eg : g.w = gameValue B := le_antisymm (bounds_value f.1 f.2).1 (bounds_value f.1 f.2).2
  have y := (Batch2.transfer f hab (e:=2*e) (by simp [width,b])).2
  simp only [Paper01.Upper.IntervalSolver.midpoint,b,eg] at y
  rw [abs_le] at hz y ⊢
  constructor <;> linarith

theorem Can.toValue
    (h : Can r q (1/8) (fun (a : Grid n J) (x : ℝ) => |x - gameValue (realGame (board a))| ≤ δ))
    (hq : 0<q) (hJ : 0<J) (hδ : δ+1/(J:ℝ) ≤ s/2) (D : InputClass) :
    Limited n D .value s r q := by
  have good : Solves n D r q (1/8) (fun A (x : ℝ) => |x - gameValue (realGame A)| ≤ s/2) :=
    h.solve hq D (fun _ ha _ hx => stable (approx hJ ha) hx hδ)
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := good
  let := m
  let := fi
  refine ⟨Ω,fi,m,μ,prob,sg,ask,out,fun A ha => ⟨(ok A ha).1,?_⟩⟩
  exact le_trans (by norm_num : (2:ℝ)/3 ≤ 1-1/8) (ok A ha).2

theorem Can.toHybrid {rows cols : Finset (Fin n)}
    (h : Can r q e (fun (a : Grid n J) (x : Answer n) =>
      Hybrid δ rows cols (realGame (board a)) x))
    (hq : 0<q) (hJ : 0<J) (hδ : δ+1/(J:ℝ) ≤ s) (D : InputClass) :
    Solves n D r q e (fun A x => Hybrid s rows cols (realGame A) x) := by
  apply h.solve hq D
  intro A ha x hx
  let B := realGame (board (grid J A))
  have le : δ ≤ s := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(J:ℝ))).trans hδ
  have up (i : Fin n) (hi : mean x.col (B i) ≤ x.lo+δ) :
      mean x.col (realGame A i) ≤ x.lo+s := by
    apply (mean_mono x.col fun j => (approx hJ ha i j).2).trans
    change E x.col.val (fun j => B i j + 1/J) ≤ _
    change E x.col.val (B i) ≤ _ at hi
    rw [E_add,E_const x.col.property]
    linarith
  have lo (j : Fin n) (hj : x.lo-δ ≤ mean x.row (fun i => B i j)) :
      x.lo-s ≤ mean x.row (fun i => realGame A i j) :=
    (sub_le_sub_left le _).trans (hj.trans (mean_mono x.row fun i => (approx hJ ha i j).1))
  refine ⟨stable (approx hJ ha) hx.1 hδ,fun i hi => up i (hx.2.1 i hi),
    fun j hj => lo j (hx.2.2.1 j hj),?_,?_⟩
  · apply le_trans _ hx.2.2.2.1
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hn => (mem_filter.mp hi).2.not_ge (up i hn)⟩
  · apply le_trans _ hx.2.2.2.2
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hn => (mem_filter.mp hj).2.not_ge (lo j hn)⟩

theorem Can.toBoth
    (h : Can r q e (fun (a : Grid n J) (x : Answer n) => Batch2.valid δ (board a) x))
    (hq : 0<q) (hJ : 0<J) (hδ : δ+2*(1/(J:ℝ)) ≤ s) (he : e ≤ 1/4) (D : InputClass) :
    Complexity.Exact n D s r q := by
  have good : Solves n D r q e (Batch2.success s) :=
    h.solve hq D (fun _ ha _ hx => Batch2.transfer hx.1 (approx hJ ha)
      ((add_le_add_left hx.2 _).trans hδ))
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := good
  let := m
  let := fi
  refine ⟨Ω,fi,m,μ,prob,sg,ask,fun w t => pack .both (out w t),
    fun A ha => ⟨(ok A ha).1,?_⟩⟩
  apply (show (3:ℝ)/4 ≤ 1-e by linarith).trans
  apply (ok A ha).2.trans
  exact measureReal_mono (fun w hw => packGood .both A _ hw) (measure_ne_top _ _)

#print axioms Can.toHybrid
#print axioms Can.toBoth
#print axioms Can.toValue
end
end Review
