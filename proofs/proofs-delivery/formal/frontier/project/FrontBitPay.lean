import NearModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Replacing entries by equally sized blocks with constant row and column
averages preserves value. Summing block probabilities can only improve the
full saddle gap. The hypotheses and matrix entries use the paper's rational
payoff interface; mixed strategies have real coordinates. -/
namespace Paper01.FrontBitPay
open Finset Paper01.ValueQueryModel Paper01.Upper Paper01.Upper.IntervalSolver
open HiddenPath.Search (Mixed)
noncomputable section

variable {n d : ℕ}

abbrev idx (i : Fin n) (a : Fin d) := finProdFinEquiv (i,a)

structure Regular (A : MatrixInput n) (B : MatrixInput (n*d)) : Prop where
  row_sum (i j : Fin n) (a : Fin d) : (∑ b : Fin d, B (idx i a) (idx j b)) = d*A i j
  col_sum (i j : Fin n) (b : Fin d) : (∑ a : Fin d, B (idx i a) (idx j b)) = d*A i j

private theorem sum_block {S : Type*} [AddCommMonoid S] (f : Fin (n*d) → S) :
    (∑ k, f k) = ∑ i : Fin n, ∑ a : Fin d, f (idx i a) := by
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]

def compress (x : Mixed (Fin (n*d))) : Mixed (Fin n) where
  weight i := ∑ a : Fin d, x.weight (idx i a)
  nonneg i := sum_nonneg fun a _ => x.nonneg (idx i a)
  total := (sum_block x.weight).symm.trans x.total

private def expand [NeZero d] (x : Mix (Fin n)) : Mix (Fin (n*d)) :=
  ⟨fun i => x.val (finProdFinEquiv.symm i).1 / d,
   fun i => div_nonneg (x.property.1 (finProdFinEquiv.symm i).1) (Nat.cast_nonneg _), by
     rw [sum_block]
     have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
     simpa [idx, mul_div_cancel₀ _ hd, mul_div_assoc'] using x.property.2⟩

abbrev arr {r : ℕ} (A : MatrixInput r) (i j : Fin r) : ℝ := A i j

private theorem row_identity {A : MatrixInput n} {B : MatrixInput (n*d)}
    (reg : Regular A B) (x : Mixed (Fin (n*d))) (j : Fin n) :
    (∑ b : Fin d, mean (OutputMatch.upperModelStrategy x) (fun k => arr B k (idx j b))) =
      (d:ℝ) * mean (OutputMatch.upperModelStrategy (compress x)) (fun i => arr A i j) := by
  have block (i : Fin n) (a : Fin d) : ∑ b : Fin d, arr B (idx i a) (idx j b) = (d:ℝ) * arr A i j := by
    unfold arr
    exact_mod_cast reg.row_sum i j a
  change (∑ b : Fin d, ∑ k, x.weight k * arr B k (idx j b)) =
    (d:ℝ) * ∑ i, (∑ a : Fin d, x.weight (idx i a)) * arr A i j
  rw [sum_comm, sum_block]
  simp_rw [← mul_sum, block]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  ring

private theorem from_expand [NeZero d] {A : MatrixInput n} {B : MatrixInput (n*d)}
    (reg : Regular A B) (x : Mix (Fin n)) (j : Fin n) (b : Fin d) :
    mean (expand (d:=d) x) (fun k => arr B k (idx j b)) = mean x (fun i => arr A i j) := by
  have block (i : Fin n) : (∑ a : Fin d, arr B (idx i a) (idx j b)) = (d:ℝ)*arr A i j := by
    unfold arr
    exact_mod_cast reg.col_sum i j b
  rw [mean, sum_block]
  apply sum_congr rfl
  intro i _
  simp only [expand,idx,Equiv.symm_apply_apply]
  rw [← mul_sum]
  change x.val i / (d:ℝ) * (∑ a : Fin d, arr B (idx i a) (idx j b)) = _
  rw [block]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp [hd]

private theorem lower_compress [NeZero d] {A : MatrixInput n} {B : MatrixInput (n*d)}
    (reg : Regular A B) (x : Mixed (Fin (n*d))) (v : ℝ)
    (hv : lower (arr B) (OutputMatch.upperModelStrategy x) v) :
    lower (arr A) (OutputMatch.upperModelStrategy (compress x)) v := by
  intro j
  have H := sum_le_sum (s:=univ) (fun (b : Fin d) _ => hv (idx j b))
  rw [row_identity reg x j] at H
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  exact (le_of_mul_le_mul_left (by simpa using H) hd)

theorem value_eq [NeZero d] {A : MatrixInput n} {B : MatrixInput (n*d)}
    (reg : Regular A B) : gameValue (arr B) = gameValue (arr A) := by
  unfold gameValue
  congr 1
  ext v
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_, lower_compress reg (OutputMatch.lowerModelStrategy x) v hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨expand x, ?_⟩
    intro j
    obtain ⟨⟨k,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (from_expand reg x k b) ▸ hx k

private def tr (A : MatrixInput n) : MatrixInput n := fun i j => A j i

private theorem transposed {A : MatrixInput n} {B : MatrixInput (n*d)} (reg : Regular A B) :
    Regular (tr A) (tr B) :=
  ⟨fun i j a => reg.col_sum j i a, fun i j b => reg.row_sum j i b⟩

theorem gap_le [NeZero n] [NeZero d] [NeZero (n*d)]
    {A : MatrixInput n} {B : MatrixInput (n*d)} (reg : Regular A B) (x y : Mixed (Fin (n*d))) :
    fullGap (arr A) (OutputMatch.upperModelStrategy (compress x))
        (OutputMatch.upperModelStrategy (compress y)) ≤
      fullGap (arr B) (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) := by
  classical
  unfold fullGap
  apply sub_le_sub
  · apply sup'_le
    intro i _
    let top := univ.sup' univ_nonempty (fun k => mean (OutputMatch.upperModelStrategy y) (arr B k))
    have H : ∑ a : Fin d, mean (OutputMatch.upperModelStrategy y) (arr B (idx i a)) ≤
        ∑ _a : Fin d, top :=
      sum_le_sum (fun a _ => le_sup' (fun k => mean (OutputMatch.upperModelStrategy y) (arr B k))
          (mem_univ (idx i a)))
    change ∑ a : Fin d, mean (OutputMatch.upperModelStrategy y)
        (fun k => arr (tr B) k (idx i a)) ≤ _ at H
    rw [row_identity (transposed reg) y i] at H
    have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
    apply le_of_mul_le_mul_left (a:= (d:ℝ)) _ hd
    simpa [top,tr,arr] using H
  · apply le_inf'
    intro j _
    apply lower_compress reg
    intro k
    exact inf'_le _ (mem_univ k)

#print axioms value_eq
#print axioms gap_le
end
end Paper01.FrontBitPay
