import Edge2CoarseSpread
import Edge2CoarseCoins
import E3Paper

/-! The column lower bound for all fixed tolerances below 1/2.
The input is a square binary matrix with two possible Bernoulli row laws.
The sole restriction on the stop is stabilization on the finite hard family. -/
namespace Edge2.Coarse
open Finset MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision RangeProof
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
universe u
variable {n d k : ℕ} {s : Rates} {π x Q : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

def decode (_ : Cell n) (b : Bool) : ℚ := if b then 1 else 0
def board (B : Board n n) : MatrixInput n := fun i j => oracle id decode B (i,j)
theorem binary (B : Board n n) : NearModel.Binary (board B) := by
  intro i j
  cases e : B i j <;> simp [board,oracle,decode,e]
theorem rowPay (B : Board n n) (y : Mix (Fin n)) (a : Fin n) :
    Paper01.Upper.IntervalSolver.mean y (RealBoard (board B) a) = pay y.val (B a) := by
  apply sum_congr rfl
  intro j _
  cases e : B a j <;> simp [RealBoard,board,oracle,decode,bit,e]
theorem value {B : Board n n} (hb : ¬poor s B) :
    gameValue (RealBoard (board B)) ≤ s.p+s.e := by
  obtain ⟨y,dy,hy⟩ := not_not.mp hb
  let z : Mix (Fin n) := ⟨y,dy⟩
  have lo : lower (RealBoard (board B)) z 0 := by
    intro j
    apply sum_nonneg
    intro i _
    apply mul_nonneg (z.property.1 i)
    rcases binary B i j with h|h <;> simp [RealBoard,h]
  have hi : upper (RealBoard (board B)) z (s.p+s.e) := by
    intro i
    rw [rowPay]
    exact hy i
  exact (bounds_value lo hi).2

/-- Fixing the tape gives a common horizon for the finitely many boards.
No measurability of this derived horizon is used. -/
theorem enough (alg : HaltingColumn n μ x Q ∨ Finds n μ x Q) :
    ∃ (ask : Ω → Rule (Cell n) ℚ)
      (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
      (W : Board n n → Set Ω) (C : Board n n → Ω → ℝ),
      (∀ B, MeasurableSet (W B) ∧ (2/3:ℝ) ≤ μ.real (W B) ∧
        Integrable (C B) μ ∧ (∫ w, C B w ∂μ) ≤ Q) ∧
      ∀ w, ∃ R, ∀ B,
        (w ∈ W B → Secure x (board B) (out w (observe ask R (board B) w))) ∧
        ((addresses (observe ask R (board B) w)).card:ℝ) = C B w := by
  rcases alg with ⟨ask,out,Y,C,W,ok⟩|⟨R,ask,out,W,ok⟩
  · have run (B : Board n n) := ok (board B) (binary B)
    refine ⟨ask,out,fun B => W (board B),fun B => C (board B),
      fun B => ⟨(run B).2.1,(run B).2.2.1,(run B).2.2.2.2⟩,?_⟩
    intro w
    choose t stop using (fun B => (run B).1 w)
    let R := univ.sup t
    have endpt (B : Board n n) := stop B R (le_sup (mem_univ B))
    refine ⟨R,fun B => ⟨?_,(endpt B).2⟩⟩
    rw [(endpt B).1]
    exact (run B).2.2.2.1 w
  have run (B : Board n n) := ok (board B) (binary B)
  exact ⟨ask,out,fun B => W (board B),fun B w => ((addresses (observe ask R (board B) w)).card:ℝ),
    fun B => ⟨(run B).1,(run B).2.1,(run B).2.2.2⟩,
    fun w => ⟨R,fun B => ⟨(run B).2.2.1 w,rfl⟩⟩⟩

theorem finite [IsProbabilityMeasure μ] (hn : 0 < n) (hd : 0 < d) (hk : 0 < k)
    (hs : OK s) (hπ : Strict π) (hx : x ≤ s.s)
    (numeric : allowance s π n d + (smoothError n n k s π + coverError n n d s) ≤ 5/12)
    (alg : HaltingColumn n μ x Q ∨ Finds n μ x Q) : (n:ℝ)*d/8 ≤ Q := by
  obtain ⟨ask,out,W,C,run,endpt⟩ := enough alg
  let bad := fun B : Board n n => poor s B ∨ ¬covers d B
  let P := priorLaw n n s π
  have hP : Dist P := densityDist hs (fun _ => hπ)
  have le (B : Board n n) : flag (bad B) ≤ flag (poor s B) + flag (¬covers d B) := by
    by_cases h : poor s B
    · rw [flag_yes h]
      exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
    rw [flag_no h,zero_add]
    simp only [bad,h,false_or,le_refl]
  have prob := hP.mono le
  rw [E_add] at prob
  have bound := prob.trans (add_le_add (smoothBound hs hπ hk n hn) (coverBound hs hπ n n d))
  apply privateCoins (μ:=μ) hd hs hπ bad (fun B w => w ∈ W B) C
    (fun B => (run B).1) (fun B => (run B).2.1) (fun B => (run B).2.2.1)
    (fun B => (run B).2.2.2) _ ((add_le_add le_rfl bound).trans numeric)
  intro w
  obtain ⟨R,stop⟩ := endpt w
  obtain ⟨t,ht⟩ := transcriptTree (m:=n) id decode (ask w) R (fun h => (out w h).val)
  refine ⟨t,?_,fun B => (Nat.cast_le.mpr (ht B).2).trans_eq (stop B).2⟩
  intro B hw good
  have g := not_or.mp good
  let y := out w (observe ask R (board B) w)
  have a : answer B t = y.val := (ht B).1
  rw [a]
  have fit (i : Fin n) : pay y.val (B i) ≤ threshold s := by
    rw [← rowPay]
    exact ((stop B).1 hw i).trans (add_le_add (value g.1) hx)
  exact ⟨⟨y.property,coverSpread hs (not_not.mp g.2) y.property fit⟩,fit⟩

#print axioms enough
#print axioms finite
end
end Edge2.Coarse