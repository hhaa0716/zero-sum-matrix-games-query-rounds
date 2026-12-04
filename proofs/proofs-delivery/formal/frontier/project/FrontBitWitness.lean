import FrontBitSpec
import FrontBitCell
import FrontBitRegular
import FrontGameSearch
import FrontSearchMass

/-! Binary games obtained by regular cyclic blocks.  The public clone
coordinates change the answer at a queried cell by a deterministic map.
The last hidden row is identified only up to its whole set of clones;
the test for strategy search uses their total mass. -/
namespace Paper01.FrontBitWitness
open FrontEncoding FrontDigit Paper01.ValueQueryModel Paper01.PathCollision
open BinaryReduction.WholeWindow Adaptive
open scoped Classical
noncomputable section

private theorem hard_succ (h l m R : ℕ) (hh : 0 < h) (hm : 2 ≤ m) (hr : R ≤ h*(l+1))
    (s : ℝ) (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*(l+1)+1))) :
    FrontBitSpec.Hard h (l+1) m R s hh (by omega) := by
  classical
  let n := dimension h l m
  let d := 2*h
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega : 0 < m))).ne'⟩
  let : NeZero d := ⟨(Nat.mul_pos (by norm_num) hh).ne'⟩
  let : NeZero (n*d) := ⟨(Nat.mul_pos (NeZero.pos n) (NeZero.pos d)).ne'⟩
  let W := World h l m
  let A (bit : Bool) (w : W) : MatrixInput n := FrontGame.board bit (row w) (digit w)
  let G (bit : Bool) (w : W) : MatrixInput (n*d) := FrontBitBlocks.matrix d (A bit w)
  have reg (bit : Bool) (w : W) : FrontBitPay.Regular (A bit w) (G bit w) := by
    apply FrontBitBlocks.regular
    intro i j
    exact FrontBitBlocks.grid hh bit _ _
  have eqc : (FrontPay.count h l : ℝ) = (h:ℝ)*(l+1)+1 := by
    unfold FrontPay.count
    push_cast
    ring
  let rr (q : Cell (n*d)) := (rowCode h l m (finProdFinEquiv.symm q.1).1).1
  let rx (q : Cell (n*d)) := (rowCode h l m (finProdFinEquiv.symm q.1).1).2
  let bp (q : Cell (n*d)) := colBlock h l m (finProdFinEquiv.symm q.2).1
  let vw (q : Cell (n*d)) := wordAt h l m (finProdFinEquiv.symm q.2).1
  let E (x : Cell (n*d)) (a : ℚ) :=
    FrontBitBlocks.entry a (finProdFinEquiv.symm x.1).2 (finProdFinEquiv.symm x.2).2
  let sim (w : W) := FrontBitCell.simAnswer rr rx bp vw E w
  have trace (B : ℕ) (ask : Rule (Cell (n*d)) ℚ) :
      ∃ bad : Finset W, (bad.card : ℝ) ≤ (Fintype.card W : ℝ)*B*(1/((m:ℝ)^(l+1)*m)) ∧
        ∀ w ∉ bad, ∀ bit, FrontTransfer.cappedTrace ask B R (G bit w) =
          run (capped ask B) (sim w) R := by
    obtain ⟨bad,size,agrees⟩ := FrontBitCell.couple rr rx bp vw E R B hr ask
    exact ⟨bad,by simpa only [Nat.cast_pow] using size,agrees⟩
  refine ⟨W,inferInstance,inferInstance,G,?_,?_,?_,?_⟩
  · exact fun bit w => FrontBitBlocks.matrix_binary (d:=d) (A bit w)
  · intro w
    change Upper.IntervalSolver.gameValue (FrontBitPay.arr (G false w)) + _ ≤
      Upper.IntervalSolver.gameValue (FrontBitPay.arr (G true w))
    rw [FrontBitPay.value_eq (reg false w),FrontBitPay.value_eq (reg true w)]
    have sep := FrontGame.separation hh (row w) (digit w)
    rw [eqc] at sep
    simpa only [A, FrontBitPay.arr, Nat.cast_add, Nat.cast_one] using sep
  · intro B ask
    obtain ⟨bad,size,agree⟩ := trace B ask
    exact ⟨bad,size,fun w hw => (agree w hw false).trans (agree w hw true).symm⟩
  · intro B ask read
    let gamma := FrontSearchCore.mass h (l+1) s
    have hg : 0 < gamma := FrontSearchCore.mass_pos h (l+1) hh s (by simpa using hs)
    let tr (w : W) := run (capped ask B) (sim w) R
    let x (w : W) := FrontBitPay.compress (read (tr w)).1
    let last (w : W) := rowIndex (FrontSearchMass.lastRole h l) (row w (FrontSearchMass.lastRole h l))
    obtain ⟨bad,size,agree⟩ := trace B ask
    have vis (u w : W) (same : key R u = key R w) : tr u = tr w :=
      FrontBitCell.sim_trace_visible rr rx bp vw E (capped ask B) R same
    have rare := FrontSearchMass.hidden hr x
      (fun u w same => congrArg (fun tt => FrontBitPay.compress (read tt).1) (vis u w same)) hg
    apply NearRiskCore.search_bound bad (Finset.univ.filter (fun w : W => gamma ≤ (x w).weight (last w)))
    · calc
        _ ≤ (Fintype.card W : ℝ)*B*(1/((m:ℝ)^(l+1)*m)) := size
        _ = _ := by ring
    · calc
        _ ≤ (Fintype.card W : ℝ)/(gamma*((m^(l+1):ℕ):ℝ)) := rare
        _ = _ := by push_cast; ring
    · intro w win hw
      rw [agree w hw true] at win
      have prog := (FrontBitPay.gap_le (reg true w) (read (tr w)).1 (read (tr w)).2).trans win
      have mass := FrontGame.strong_gap_mass hh (row w) (digit w) s
        (FrontBitPay.compress (read (tr w)).1) (FrontBitPay.compress (read (tr w)).2) prog
      rw [eqc] at mass
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [gamma,FrontSearchCore.mass,x,last,Nat.cast_add,Nat.cast_one] using mass

theorem hard (h L m R : ℕ) (hh : 0 < h) (hL : 0 < L) (hm : 2 ≤ m) (hr : R ≤ h*L)
    (s : ℝ) (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1))) : FrontBitSpec.Hard h L m R s hh (by omega) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  exact hard_succ h l m R hh hm hr s (by simpa using hs)

#print axioms hard
end
end Paper01.FrontBitWitness
