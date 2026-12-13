import Edge2Marks

/-! Reweight a marked column to the fair product. The reverse likelihood
has exact second moment, avoiding a conditioning argument on selected
columns. -/
namespace Edge2
open Finset
noncomputable section
variable {m n k : ℕ} {s : ℝ} {H : Row m}
def colP (s : ℝ) (H : Row m) := bits (fun i => rowRate s (H i))
def invFactor (q : ℝ) (b : Bool) := (1/2) / atom q b
def weight (s : ℝ) (H : Row m) (x : Row m) :=
  ∏ i, invFactor (rowRate s (H i)) (x i)
def residual (s a : ℝ) (i : Fin m) (x : Row m) :=
  a*(bit (x i)-1/2)-s

theorem rowStrict (hs : 0 < s) (hs' : s ≤ 1/32) (b : Bool) :
    Strict (rowRate s b) := by
  unfold rowRate;split
  · exact strictBias hs hs'
  · constructor <;> norm_num
theorem colDist (hs : 0 < s) (hs' : s ≤ 1/32) (H : Row m) : Dist (colP s H) := by
  apply bitsDist;intro i
  have h := rowStrict hs hs' (H i)
  exact ⟨h.1.le,h.2.le⟩
theorem weightPos (hs : 0 < s) (hs' : s ≤ 1/32) (H x : Row m) : 0 < weight s H x :=
  prod_pos (fun i _ => div_pos (by norm_num) (atompos (rowStrict hs hs' _) _))
theorem fairChange (hs : 0 < s) (hs' : s ≤ 1/32) (H x : Row m) :
    colP s H x * weight s H x = ordinary m x := by
  unfold colP weight ordinary bits product
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [invFactor,mul_div_cancel₀ _ (atompos (rowStrict hs hs' _) _).ne']
  cases x i <;> norm_num [atom]

theorem weightedResidual (hs : 0 < s) (hs' : s ≤ 1/32) (H : Row m)
    (a : ℝ) (i : Fin m) :
    E (colP s H) (fun x => weight s H x * residual s a i x) = -s := by
  have e : E (colP s H) (fun x => weight s H x * residual s a i x) =
      E (ordinary m) (residual s a i) := by
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc,fairChange hs hs']
  rw [e,ordinary]
  unfold residual
  rw [oneBit _ (fun _ => halfReg) i (fun b => a*(bit b-1/2)-s)]
  simp [E,atom,bit];ring

theorem inverseBit (hs : 0 < s) (hs' : s ≤ 1/32) (b : Bool) :
    E (atom (rowRate s b)) (fun x => invFactor (rowRate s b) x ^ 2) ≤
      if b then drift s else 1 := by
  cases b
  · norm_num [E,invFactor,rowRate,atom]
  · simp only [rowRate,if_true]
    have hq := strictBias hs hs'
    have h0 := hq.1
    have h1 := sub_pos.mpr hq.2
    have den : 3/16 ≤ bias s * (1-bias s) := by unfold bias; nlinarith
    have e : E (atom (bias s)) (fun x => invFactor (bias s) x ^ 2) =
        1+(bias s-1/2)^2/(bias s*(1-bias s)) := by
      simp [E,invFactor,atom]
      field_simp;ring
    rw [e,drift]
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 342*s^2)
    have eq : (bias s-1/2)^2 = 64*s^2 := by unfold bias;ring
    nlinarith [sq_nonneg s]

theorem weightMoment (hs : 0 < s) (hs' : s ≤ 1/32)
    (hk : (hits H).card ≤ k) :
    E (colP s H) (fun x => weight s H x ^ 2) ≤ drift s ^ k := by
  let F (i : Fin m) (x : Bool) := invFactor (rowRate s (H i)) x ^ 2
  have id : (fun x => weight s H x ^ 2) = product F := by
    funext x
    unfold weight product F
    exact Finset.prod_pow .. |>.symm
  rw [id,colP,bits,productE]
  have hpos (i : Fin m) (_ : i ∈ univ) : 0 ≤ E (atom (rowRate s (H i))) (F i) := by
    have h := rowStrict hs hs' (H i)
    exact (atomDist ⟨h.1.le,h.2.le⟩).nn fun _ => sq_nonneg _
  apply le_trans (prod_le_prod hpos (fun i _ => inverseBit hs hs' (H i)))
  rw [← prod_filter,prod_const]
  exact pow_le_pow_right₀ (by unfold drift;nlinarith [sq_nonneg s]) hk

#print axioms weightMoment
#print axioms weightedResidual
end
end Edge2
