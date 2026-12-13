import M5Sides
import M5Compile

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}

def stitch (k : ℕ) (δ : ℝ) (x : Answer n) (p y : Vec n) : Answer n :=
  ⟨(x.lo-3*δ)/(k+1:ℝ),(k+x.lo+3*δ)/(k+1:ℝ),p,y⟩

theorem joint [NeZero n] (hJ : 0<J) (op : Offers n J k r q e δ)
    (hq : 0 ≤ q) (hc : 1 ≤ logN (k+2) n) (he : 0 < e) (hd : 0 < δ)
    (hs : Stages n k (2*δ) e) :
    let b := budget n k (2*δ) (logN (k+2) n) q
    Can (r+(k+r+(k+r))) (q+(b+b)) (e+((k+1:ℝ)*e+(k+1:ℝ)*e))
      (fun (a : Grid n J) y => Batch2.valid ((k+6*δ)/(k+1:ℝ)) (board a) y) := by
  apply (op ∅ (Or.inr (by simp [narrow];positivity))).bind
  intro x
  apply (side x (leftGood n hJ δ) op hq hc he hd hs).bind
  intro p
  apply (side x (rightGood n hJ δ) op hq hc he hd hs).map (stitch k δ x p)
  intro a y hy hp hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    change (x.lo-3*δ)/(k+1:ℝ) ≤ mean p (fun i => realGame (board a) i j)
    have b := hp hx j
    rw [flip_pay] at b
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro i
    change mean y (realGame (board a) i) ≤ (k+x.lo+3*δ)/(k+1:ℝ)
    have b := hy hx i
    change (k+1:ℝ)*mean y (realGame (board a) i) ≤ k+(x.lo+δ)+2*δ at b
    rw [le_div_iff₀ (by positivity)]
    linarith
  · simp only [width,stitch,← sub_div]
    exact le_of_eq (by ring)

open BinaryReduction.WholeWindow
theorem build [NeZero n] {s : ℝ} (D : InputClass) (hJ : 0<J)
    (op : Offers n J k r (C*n*logN (k+2) n) e δ)
    (hC : 0 < C) (hc : 1 ≤ logN (k+2) n) (he : 0 < e) (hd : 0 < δ)
    (hs : Stages n k (2*δ) e)
    (target : (k+6*δ)/(k+1:ℝ)+2*(1/(J:ℝ)) ≤ s)
    (risk : e+((k+1:ℝ)*e+(k+1:ℝ)*e) ≤ 1/4) :
    Complexity.Exact n D s (r+(k+r+(k+r)))
      ((3*C+2*k*rate (2*δ))*n*logN (k+2) n) := by
  have np := NeZero.pos n
  have lp : 0 < logN (k+2) n := by linarith
  have rp : 0 < rate (2*δ) := by unfold rate;positivity
  have h := joint hJ op (by positivity) hc he hd hs
  apply Review.Can.toBoth _ (by positivity) hJ target risk D
  apply h.mono _ le_rfl fun _ _ => id
  exact le_of_eq (by unfold budget;ring)

#print axioms joint
#print axioms build
end
end Review.Stair
