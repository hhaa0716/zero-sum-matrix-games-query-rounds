import Q5Size

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {T : ℕ} {d H L b g C B : ℝ}

theorem assemble [NeZero n] (hd : 0<d) (hb : 1≤b) (hL : 1≤L) (hM : 0<M) (hJ : 0<J)
    (hH : 0<H) (small : H ≤ n*shrink L) (rare : H*shrink L < 1)
    (good : 2*shrink b ≤ d) (eb : 8*shrink b ≤ e) (el : 4*shrink L ≤ e)
    (oracle : Oracle n J M m r q e d)
    (steps : RoundBudget.star L < RoundBudget.star b + k)
    (rows cols : Finset (Fin n)) (hT : 0<T) (big : 2 ≤ T*d)
    (few : (T:ℝ)*H ≤ (n:ℝ)^(0.8:ℝ)) (hq : 0≤q) {l : ℕ}
    (room : (l:ℝ)+T*(4*n*shrink L) ≤ m)
    (hit : exp ((M:ℝ)*(2*log n)-l*(H/(2*n))) ≤ e) :
    Can (T*(r+3+k)) (T*stageCost n M q d L b (prescribed rows cols)) (e+T*(3*e))
      (fun (x : Grid n J) a => Hybrid (5*d) rows cols (realGame (board x)) a) := by
  let D := prescribed rows cols
  have cq : 0 ≤ stageCost n M q d L b D := by
    have := rate_pos d
    have bp : 0 < b := by linarith
    have lp : 0 < L := by linarith
    unfold stageCost;positivity
  have ce : 0 ≤ 3*e := by linarith [shrink_pos b]
  rw [show r+3+k=r+(1+((1+k)+1)) by omega,← Nat.zero_add (T*_),←zero_add
    ((T:ℝ)*stageCost n M q d L b (prescribed rows cols))]
  apply (seed d hit).bind
  intro u
  have it := ledger room D (stage hd hb hL hM hJ hH small rare good eb el oracle steps D)
    cq ce u le_rfl
  apply it.map (solve hM hT)
  exact fun x B h ok => (h ok).hybrid hM hT big few

theorem stage_bound (hg : 1≤g) (hb : 1≤B) (hc : 1≤C) (hM : (M:ℝ) ≤ C*n)
    (hq : q ≤ 2*C*n) (D : Finset (Label n)) (hD : L*D.card ≤ 8*n*g) (d : ℝ) :
    stageCost n M q d L (B*g) D ≤ (3*C + (2*B+12)*rate d)*n*g := by
  have dp := rate_pos d
  have bg := one_le_mul_of_one_le_of_one_le hb hg
  have le : exp (-(B*g)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have pos : 0 ≤ rate d*n := by positivity
  have y := mul_le_mul_of_nonneg_left le pos
  have y' := mul_le_mul_of_nonneg_left hg pos
  have y'' := mul_le_mul_of_nonneg_left hg (show 0 ≤ C*n from
    mul_nonneg (by linarith) (Nat.cast_nonneg _))
  unfold stageCost
  linarith only [y,y',y'',hM,hq,mul_le_mul_of_nonneg_left hD dp.le]

theorem large_start {d e : ℝ} (hd : 0<d) (he : 0<e) :
    ∃ B, 1 ≤ B ∧ 2*shrink B ≤ d ∧ 8*shrink B ≤ e := by
  let B := 1+2/d+8/e
  have p : 0 < 2/d := by positivity
  have p' : 0 < 8/e := by positivity
  have y : 2/d ≤ exp (2*B) ∧ 8/e ≤ exp (2*B) := by
    have z := add_one_le_exp (2*B)
    unfold B at *
    constructor <;> linarith
  refine ⟨B,by unfold B;linarith,?_,?_⟩
  · rw [shrink,neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [(div_le_iff₀ hd).mp y.1]
  rw [shrink,neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [(div_le_iff₀ he).mp y.2]

#print axioms assemble
#print axioms stage_bound
#print axioms large_start
end
end Review

