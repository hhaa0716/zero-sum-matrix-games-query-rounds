import Edge2CoarseMarks
import Edge2Smooth

/-! Reweight a marked column to the fair product. The reverse likelihood
has exact second moment, avoiding a conditioning argument on selected
columns. -/
namespace Edge2.Coarse
open Finset
noncomputable section
variable {m n k : ℕ} {s : Rates} {H : Row m}
def colP (s : Rates) (H : Row m) := bits (fun i => rowRate s (H i))
def invFactor (s : Rates) (q : ℝ) (b : Bool) := atom s.p b / atom q b
def weight (s : Rates) (H : Row m) (x : Row m) :=
  ∏ i, invFactor s (rowRate s (H i)) (x i)
def residual (s : Rates) (i : Fin m) (x : Row m) :=
  bit (x i)-s.p-s.e

theorem rowStrict (hs : OK s) (b : Bool) :
    Strict (rowRate s b) := by
  unfold rowRate;split
  · exact hs.hq
  · exact hs.hp
theorem colDist (hs : OK s) (H : Row m) : Dist (colP s H) := by
  apply bitsDist;intro i
  have h := rowStrict hs (H i)
  exact ⟨h.1.le,h.2.le⟩
theorem weightPos (hs : OK s) (H x : Row m) : 0 < weight s H x :=
  prod_pos (fun _ _ => div_pos (atompos hs.hp _) (atompos (rowStrict hs _) _))
theorem fairChange (hs : OK s) (H x : Row m) :
    colP s H x * weight s H x = bits (fun _ => s.p) x := by
  unfold colP weight bits product
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [invFactor,mul_div_cancel₀ _ (atompos (rowStrict hs _) _).ne']

theorem weightedResidual (hs : OK s) (H : Row m)
    (i : Fin m) :
    E (colP s H) (fun x => weight s H x * residual s i x) = -s.e := by
  have e : E (colP s H) (fun x => weight s H x * residual s i x) =
      E (bits (fun _ => s.p)) (residual s i) := by
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc,fairChange hs]
  rw [e]
  unfold residual
  let R : Vec m := fun _ => s.p
  have hD : Dist (bits R) := bitsDist fun _ => ⟨hs.hp.1.le,hs.hp.2.le⟩
  have h := independent R i bit (g:=fun _ => 1) (fun _ => rfl)
  simp only [mul_one,hD.const] at h
  have h1 : E (bits R) (fun x => bit (x i)) = s.p := h.trans (by simp [R,E,atom,bit])
  change E (bits R) _ = _
  rw [E_sub,E_sub,hD.const,hD.const,h1]
  ring

def drift (s : Rates) := 1 + E (atom s.q) (fun x => invFactor s s.q x ^ 2)
theorem driftOne (hs : OK s) : 1 ≤ drift s :=
  le_add_of_nonneg_right ((atomDist ⟨hs.hq.1.le,hs.hq.2.le⟩).nn fun _ => sq_nonneg _)
theorem inverseBit (hs : OK s) (b : Bool) :
    E (atom (rowRate s b)) (fun x => invFactor s (rowRate s b) x ^ 2) ≤
      if b then drift s else 1 := by
  cases b
  · have id (x : Bool) : invFactor s s.p x = 1 := div_self (atompos hs.hp x).ne'
    simp only [rowRate,Bool.false_eq_true,if_false,id,one_pow]
    exact ((atomDist ⟨hs.hp.1.le,hs.hp.2.le⟩).const 1).le
  · simp only [rowRate,if_true]
    exact le_add_of_nonneg_left zero_le_one

theorem weightMoment (hs : OK s)
    (hk : (hits H).card ≤ k) :
    E (colP s H) (fun x => weight s H x ^ 2) ≤ drift s ^ k := by
  let F (i : Fin m) (x : Bool) := invFactor s (rowRate s (H i)) x ^ 2
  have id : (fun x => weight s H x ^ 2) = product F := by
    funext x
    unfold weight product F
    exact Finset.prod_pow .. |>.symm
  rw [id,colP,bits,productE]
  have hpos (i : Fin m) (_ : i ∈ univ) : 0 ≤ E (atom (rowRate s (H i))) (F i) := by
    have h := rowStrict hs (H i)
    exact (atomDist ⟨h.1.le,h.2.le⟩).nn fun _ => sq_nonneg _
  apply le_trans (prod_le_prod hpos (fun i _ => inverseBit hs (H i)))
  rw [← prod_filter,prod_const]
  exact pow_le_pow_right₀ (driftOne hs) hk

#print axioms weightMoment
#print axioms weightedResidual
end
end Edge2.Coarse
