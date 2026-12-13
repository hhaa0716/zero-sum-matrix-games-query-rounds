import Edge2AdviceBoard
import Edge2AdviceCoins

namespace Edge2.Advice
open Finset MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
universe u
variable {n m N K d : ℕ} {G I J : Type} [Fintype G] [DecidableEq G] [Fintype J]
variable {p : Public n K} (b : Blocks p G I J) (f : CellMap m N I J)
variable [NeZero m] [NeZero N]
def multiplicity (b : Blocks p G I J) (g : G) := ∑ c, flag (b.group c = g)
omit [Fintype G] in
theorem promise (hK : 0 < K) {B : Board m N} {z : J → ℝ} (hz : Dist z)
    (fit : ∀ a g, multiplicity b g * E z (val f B a) ≤ 1) : Promised p (game b f B) := by
  let r (j : Fin n) := (p.cls j,b.cols j)
  obtain ⟨l,hl⟩ := Function.surjective_iff_hasRightInverse.mp (show Function.Surjective r from b.full)
  let mix : Fin K × J → ℝ := fun t => avg K t.1 * z t.2
  let y : Mix (Fin n) := ⟨send l mix,sendDist l (bothDist (avgDist hK) hz)⟩
  have cl (c : Fin K) (j : J) : p.cls (l (c,j)) = c := congrArg Prod.fst (hl (c,j))
  have col (c : Fin K) (j : J) : b.cols (l (c,j)) = j := congrArg Prod.snd (hl (c,j))
  have hi : upper (RealBoard (game b f B)) y (1/(K:ℝ)) := by
    intro i
    change E (send l mix) (RealBoard (game b f B) i) ≤ _
    rw [sendE]
    unfold mix
    rw [E_both]
    rcases e : b.rows i with c | ⟨g,a⟩
    · simp only [pub b f e B,cl,hz.const]
      simp only [E,avg,← mul_sum,uniqueFlag,mul_one,le_refl]
    simp only [hidden b f e B,cl,col,E_scale]
    unfold E avg
    rw [← mul_sum,← sum_mul]
    exact mul_le_of_le_one_right (by positivity) (fit a g)
  have h := bounds_value (lowerHalf b f hK B) hi
  exact ⟨binary b f B,fun c => pub b f (b.pre c) B,le_antisymm h.2 h.1⟩

def Solver (p : Public n K) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (s Q : ℝ) :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
    (Y : MatrixInput n → Ω → Mix (Fin n)) (C : MatrixInput n → Ω → ℝ)
    (W : MatrixInput n → Set Ω),
    ∀ A : MatrixInput n, Promised p A →
    (∀ w, ∃ t, ∀ k, t ≤ k → out w (observe ask k A w) = Y A w ∧
      ((addresses (observe ask k A w)).card:ℝ) = C A w) ∧
    MeasurableSet (W A) ∧ (2/3:ℝ) ≤ μ.real (W A) ∧
    (∀ w ∈ W A, Secure s A (Y A w)) ∧
    Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s Q : ℝ}
theorem transfer (hK : 0 < K) {P : Board m N → ℝ} {GoodInput : Board m N → Prop}
    {Test : Vec N → Board m N → Prop} {A : ℝ}
    (hard : Hard m N d P GoodInput Test A)
    (map : (J → ℝ) → Vec N)
    (lift : ∀ B, GoodInput B → ∃ z : J → ℝ, Dist z ∧
      ∀ a g, multiplicity b g * E z (val f B a) ≤ 1)
    (back : ∀ B, GoodInput B → ∀ z : J → ℝ, Dist z →
      (∀ a, E z (val f B a) ≤ (Fintype.card G:ℝ)*(1/K+s)) → Test (map z) B)
    (alg : Solver p μ s Q) : (m:ℝ)*d/128 ≤ Q := by
  classical
  obtain ⟨ask,out,Y,C,W,ok⟩ := alg
  have prom (B) (g : GoodInput B) : Promised p (game b f B) := by
    obtain ⟨z,hz,fit⟩ := lift B g
    exact promise b f hK hz fit
  have run (B) (g : GoodInput B) := ok _ (prom B g)
  apply promised (μ:=μ) hard (fun B => W (game b f B)) (fun B => C (game b f B))
    (fun B h => ⟨(run B h).2.1,(run B h).2.2.1,(run B h).2.2.2.2⟩)
  intro w
  have sat (B : Board m N) : ∃ t, ∀ k, t ≤ k → GoodInput B →
      out w (observe ask k (game b f B) w) = Y (game b f B) w ∧
      ((addresses (observe ask k (game b f B) w)).card:ℝ) = C (game b f B) w := by
    by_cases g : GoodInput B
    · obtain ⟨t,st⟩ := (run B g).1 w
      exact ⟨t,fun k h _ => st k h⟩
    exact ⟨0,fun _ _ h => False.elim (g h)⟩
  choose t stop using sat
  let R := univ.sup t
  have reached (B) := stop B R (le_sup (mem_univ B))
  obtain ⟨T,ht⟩ := transcriptTree (read b f) (decode b f) (ask w) R
    (fun h => map (send b.cols (out w h).val))
  refine ⟨T,fun B g => ⟨?_,(Nat.cast_le.mpr (ht B).2).trans_eq (reached B g).2⟩⟩
  intro hw
  have a : answer B T = map (send b.cols (out w (observe ask R (game b f B) w)).val) := (ht B).1
  rw [a,(reached B g).1]
  exact back B g _ (sendDist _ (Y _ w).property)
    (decoded b f B ((run B g).2.2.2.1 w hw) (prom B g))

#print axioms promise
#print axioms transfer
end
end Edge2.Advice