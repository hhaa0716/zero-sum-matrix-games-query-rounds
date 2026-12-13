import R5PublicModel
import R5Strong
import R5Affine

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

open FrontEncoding FrontDigit
variable {p : Public n K}

/-- Every physical public-board read is one rational strong-game cell
followed by deterministic local decoding. -/
theorem hard (hh : 0<h) (hm : 2 ≤ m) (hK : 2 ≤ K) (hr : R ≤ h*(l+1))
    (hs : K*s < 1/(2*(h:ℝ)*((h:ℝ)*(l+1)+1)))
    (b : Blocks p Unit (Fin (dimension h l m*width K h (FrontPay.count h l)))
      (Fin (dimension h l m*width K h (FrontPay.count h l)))) :
    ∃ A : World h l m → MatrixInput n,
      (∀ w, Promised p (A w)) ∧ Hard A s R (1/((m:ℝ)^(l+1)*m))
        (1/((m:ℝ)^(l+1)*FrontSearchCore.mass h (l+1) (K*s))) := by
  classical
  let : NeZero m := ⟨by omega⟩
  let P := FrontPay.count h l
  let N := dimension h l m
  let d := width K h P
  have k0 : 0<K := by omega
  have pp : 0<P := by unfold P FrontPay.count; positivity
  have dp : 0<d := by unfold d width; positivity
  have np : 0<N := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega : 0 < m))
  let : NeZero N := ⟨np.ne'⟩
  let : NeZero d := ⟨dp.ne'⟩
  let : NeZero (N*d) := ⟨(Nat.mul_pos np dp).ne'⟩
  let W := World h l m
  let A (w : W) : MatrixInput N := FrontGame.board true (row w) (digit w)
  let G (w : W) := flipGame K h P (A w)
  let B (w : W) := FrontBitBlocks.matrix d (G w)
  let U (w : W) := copied b (B w)
  have reg (w : W) : Regular (G w) (B w) := by
    apply FrontBitBlocks.regular
    intro i j
    apply rebate_grid hK hh pp (A w j i) (FrontGame.unit hh true _ _ _ _)
    exact (FrontBitBlocks.grid hh true _ _).1
  have bin (w : W) : NearModel.Binary (B w) := FrontBitBlocks.matrix_binary _
  have ok (w : W) : Promised p (U w) := by
    obtain ⟨x,hx⟩ := exact_lower (row w) (digit w) hh
    exact promise_copy b k0 (bin w) _ (regular_up (reg w) x _ (shifted_up k0 x hx))
  refine ⟨U,ok,?_⟩
  let project (y : Mix (Fin n)) := collapse (N:=N) (d:=d) (reduce b y)
  let last (w : W) := rowIndex (FrontSearchMass.lastRole h l) (row w (FrontSearchMass.lastRole h l))
  let gamma := FrontSearchCore.mass h (l+1) (K*s)
  have forced (w : W) (y : Mix (Fin n)) (win : Secure s (U w) y) :
      gamma ≤ (project y).val (last w) := by
    have a1 := security_copy b (bin w) (ok w) win
    have a2 := regular_down (reg w) _ _ a1
    have a3 := shifted_back (K:=K) (h:=h) (P:=P) (A:=A w) k0 _ a2
    have a4 := terminal (row w) (digit w) hh _ a3
    have eqc : (FrontPay.count h l : ℝ) = (h:ℝ)*(l+1)+1 := by
      unfold FrontPay.count; push_cast; ring
    rw [eqc] at a4
    simpa only [gamma,FrontSearchCore.mass,project,last,Nat.cast_add,Nat.cast_one] using a4
  let u (x : Cell n) : Fin N × Fin d := finProdFinEquiv.symm (address b x).2
  let v (x : Cell n) : Fin N × Fin d := finProdFinEquiv.symm (address b x).1
  let rr (x : Cell n) := (rowCode h l m (u x).1).1
  let rx (x : Cell n) := (rowCode h l m (u x).1).2
  let bp (x : Cell n) := colBlock h l m (v x).1
  let vw (x : Cell n) := wordAt h l m (v x).1
  let E (x : Cell n) (a : ℚ) := receipt b x
    (FrontBitBlocks.entry (rebate K h P a) (v x).2 (u x).2)
  let sim (w : W) := FrontBitCell.simAnswer rr rx bp vw E w
  intro budget ask read
  let tr (w : W) := Adaptive.run (capped ask budget) (sim w) R
  let x (w : W) := Upper.OutputMatch.lowerModelStrategy (project (read (tr w)))
  have hg : 0 < gamma := FrontSearchCore.mass_pos h (l+1) hh (K*s) (by simpa using hs)
  obtain ⟨bad,size,agrees⟩ := FrontBitCell.couple rr rx bp vw E R budget hr ask
  have vis (u w : W) (same : key R u = key R w) : tr u = tr w :=
    FrontBitCell.sim_trace_visible rr rx bp vw E (capped ask budget) R same
  have rare := FrontSearchMass.hidden hr x
    (fun u w same => congrArg (fun tt => Upper.OutputMatch.lowerModelStrategy
      (project (read tt))) (vis u w same)) hg
  apply NearRiskCore.search_bound bad (univ.filter (fun w : W => gamma ≤ (x w).weight (last w)))
  · calc
      _ ≤ (Fintype.card W:ℝ)*budget*(1/((m:ℝ)^(l+1)*m)) := by simpa only [Nat.cast_pow] using size
      _ = _ := by ring
  · calc
      _ ≤ (Fintype.card W:ℝ)/(gamma*((m^(l+1):ℕ):ℝ)) := rare
      _ = _ := by push_cast;ring
  · intro w win hw
    have eq : FrontTransfer.cappedTrace ask budget R (U w) = tr w := agrees w hw true
    rw [eq] at win
    exact mem_filter.mpr ⟨mem_univ _,forced w _ win⟩

#print axioms hard
end
end PublicRounds

