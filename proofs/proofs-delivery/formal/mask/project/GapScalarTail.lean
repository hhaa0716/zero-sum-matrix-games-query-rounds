import SamplingWeights
import Mathlib.Tactic.FinCases

namespace Paper01.GapScalarTail
open Finset
open scoped Classical
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0
def bern (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t
def col {N : ℕ} (p : Fin N → ℝ) (v : Fin N → Bool) : ℝ :=
  ∏ i, bern (p i) (v i)
def board {N m : ℕ} (p : Fin N → ℝ) (z : (Fin N × Fin m) → Bool) : ℝ :=
  ∏ a, bern (p a.1) (z a)
def mean {N m : ℕ} (z : (Fin N × Fin m) → Bool) (i : Fin N) : ℝ :=
  (∑ j, bit (z (i,j)))/(m:ℝ)

theorem col_sum {N : ℕ} (p : Fin N → ℝ) : ∑ v, col p v = 1 := by
  classical
  unfold col
  rw [← Fintype.prod_sum]
  simp [bern]

theorem col_bit {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    ∑ v, col p v * bit (v i) = p i := by
  classical
  let f (r : Fin N) (b : Bool) := bern (p r) b * (if r=i then bit b else 1)
  have prodEq (v : Fin N → Bool) : col p v * bit (v i) = ∏ r,f r (v r) := by
    simp only [f,prod_mul_distrib,col]
    simp
  simp_rw [prodEq]
  rw [← Fintype.prod_sum]
  have heq (r : Fin N) : (∑ b : Bool, f r b) = if r=i then p i else 1 := by
    by_cases hr : r=i <;> simp [f,bern,bit,hr]
  simp_rw [heq]
  simp

theorem column_board {N m : ℕ} (p : Fin N → ℝ) (z : (Fin N × Fin m) → Bool) :
    board p z = SamplingHit.drawWeight (col p) (fun j i => z (i,j)) := by
  unfold board SamplingHit.drawWeight col
  rw [Fintype.prod_prod_type,Finset.prod_comm]

/-- Absolute simultaneous row-mean concentration under the exact product bit law. -/
theorem concentration {N m : ℕ} [NeZero N] (hm : 0<m) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0<d)
    (size : 8*Real.log (48*(N:ℝ)) ≤ (m:ℝ)*d^2) :
    ∑ z ∈ univ.filter (fun z : Fin N × Fin m → Bool =>
       ∃ i, d/4 ≤ |mean z i-p i|), board p z ≤ 1/24 := by
  classical
  let F (i : Fin N) (v : Fin N → Bool) := bit (v i)
  have bprop (i : Fin N) (v : Fin N → Bool) : F i v ∈ Set.Icc (0:ℝ) (0+1) := by
    simp only [F,bit]; split <;> constructor <;> norm_num
  have pos (v : Fin N → Bool) : 0 ≤ col p v := by
    apply prod_nonneg
    intro i _
    unfold bern
    split <;> first | exact (hp i).1 | linarith [(hp i).2]
  have rate : (1:ℝ)^2 * Real.log (2*(Fintype.card (Fin N):ℝ)/(1/24)) ≤
      2*(m:ℝ)*(d/4)^2 := by
    rw [Fintype.card_fin]
    rw [show 2*(N:ℝ)/(1/24)=48*N by ring]
    nlinarith
  have base := SamplingWeights.finite_weight_tail (col p) pos (col_sum p) F 0 1 (d/4)
    (1/24) zero_lt_one (by linarith) (by norm_num) bprop hm rate
  rw [Finset.sum_filter] at base ⊢
  apply le_trans _ base
  apply le_of_eq
  let equiv : ((Fin N × Fin m) → Bool) ≃ (Fin m → Fin N → Bool) :=
    ⟨fun z j i => z (i,j),fun w a => w a.2 a.1, fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv equiv
  intro z
  change (if ∃ i, d/4 ≤ |mean z i - p i| then board p z else 0) = _
  have meq (i : Fin N) : SamplingNet.empirical (F i) (equiv z) = mean z i := rfl
  simp only [meq,F,col_bit,column_board]
  rfl

end
end Paper01.GapScalarTail
#print axioms Paper01.GapScalarTail.concentration
