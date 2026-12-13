import HellBasic
import HellLeafBase
import HellInc

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b c H : ℝ} {i : Fin n} {v : Row n} {k : Cell n}
variable {D : Node n} {t : DT n}


theorem hellBankSplit (R : D.Ready i S) (K : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (hx : |x| ≤ r) (hk : k ∉ S) (H : ℝ) :
    hellBank (insert k S) (D.push θ i v k 1) i v θ r x H +
    hellBank (insert k S) (D.push θ i v k (-1)) i v θ r x H ≤
    hellBank S D i v θ r x H := by
  have h := hellMass R K hx hk v
  have dr := hellDriftBase R K hv hx hk
  have e : charge (Function.update v i x) (insert k S) =
      (Function.update v i x k.1)^2 + charge (Function.update v i x) S := by
    unfold charge; rw [sum_insert hk]
  unfold hellBank
  rw [e]
  linear_combination 32 * dr + (512 * θ * (H - ((Function.update v i x k.1)^2 +
    charge (Function.update v i x) S)) + 32 * r^2 * n * θ^2) * h

def hellLoss (S : Finset (Cell n)) (D : Node n) (i : Fin n) (v : Row n) (θ r b c H : ℝ) :=
  D.mass θ b + D.mass θ c - 2 * D.mass θ ((b+c)/2) +
    2 * (b-c)^2 * hellBank S D i v θ r ((b+c)/2) H

theorem hellMid (hb : |b| ≤ r) (hc : |c| ≤ r) : |(b+c)/2| ≤ r := by
  rw [abs_le] at *
  constructor <;> linarith

theorem hellLossSplit (R : D.Ready i S) (K : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (hb : |b| ≤ r) (hc : |c| ≤ r) (hk : k ∉ S) (H : ℝ) :
    hellLoss (insert k S) (D.push θ i v k 1) i v θ r b c H +
    hellLoss (insert k S) (D.push θ i v k (-1)) i v θ r b c H ≤
    hellLoss S D i v θ r b c H := by
  have hm := hellMid hb hc
  unfold hellLoss
  linear_combination hellMass R K hb hk v + hellMass R K hc hk v -
    2 * hellMass R K hm hk v + 2 * (b-c)^2 * hellBankSplit R K hv hm hk H

theorem hellLeafWeight (R : D.Ready i S) (K : Scale θ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (cap : charge (Function.update v i ((b+c)/2)) S ≤ H)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a * D.mass θ b ≤ 2 * (a * D.mass θ c) + 2 * hellLoss S D i v θ r b c H := by
  obtain ⟨p,q⟩ := hellLeafBase R K hb hc
  have e := mul_le_mul_of_nonneg_left (hellBankLeaf R K (hellMid hb hc) cap)
    (show 0 ≤ 2*(b-c)^2 by positivity)
  have h1 : 0 ≤ hellLoss S D i v θ r b c H := by
    unfold hellLoss; linarith only [p,e]
  have h2 : D.mass θ b ≤ 2 * D.mass θ c + 2 * hellLoss S D i v θ r b c H := by
    unfold hellLoss; linarith only [q,e]
  linarith only [mul_le_mul_of_nonneg_left h2 ha,mul_le_mul_of_nonneg_right ha' h1]


theorem hellTreeBound (ok : Ok S q t) (R : D.Ready i S) (K : Scale θ r)
    (hv : ∀ j, |v j| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (cap : ∀ A, charge (Function.update v i ((b+c)/2)) (observed S t A) ≤ H)
    (label : ∀ A, 0 ≤ eval t A) :
    D.test θ i v t b ≤ 2 * D.test θ i v t c + 2 * hellLoss S D i v θ r b c H := by
  induction ok generalizing D with
  | @done S q z hz =>
    have hz' : 0 ≤ z := label (fun _ => true)
    rw [Node.done D K,Node.done D K]
    exact hellLeafWeight R K hb hc (cap (fun _ => true)) z hz'
      ((le_abs_self _).trans hz)
  | @read S q k l t hk hl ht il it =>
    obtain ⟨pl,pt⟩ := hellChild hl ht cap
    have el := il (R.pushOK K hv k (abs_one : |(1:ℝ)|=1)) pl (fun A => by
      have h := label (Function.update A k true)
      rw [eval,Function.update_self,if_pos rfl,hl.invariant (mem_insert_self ..)] at h
      exact h)
    have et := it (R.pushOK K hv k (by simp : |(-1:ℝ)|=1)) pt (fun A => by
      have h := label (Function.update A k false)
      rw [eval,Function.update_self,if_neg (by decide),ht.invariant (mem_insert_self ..)] at h
      exact h)
    rw [R.split K hv hb hk hl ht,R.split K hv hc hk hl ht]
    linarith only [el,et,hellLossSplit R K hv hb hc hk H]

/-- Transfer any [0,1]-valued statistic on a common adaptively stopped tree. -/
theorem hellTest (R : Scale θ r) (hv : ∀ j, |v j| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (ok : Ok ∅ q t)
    (cap : ∀ A, charge (Function.update v i ((b+c)/2)) (observed ∅ t A) ≤ H)
    (label : ∀ A, 0 ≤ eval t A) :
    pay θ (Function.update v i b) (eval t) ≤ 2 * pay θ (Function.update v i c) (eval t) +
      4 * (b-c)^2 * (512 * θ * H + 32 * r^2 * n * θ^2) := by
  have z := hellTreeBound ok (init n i) R hv hb hc cap label
  unfold hellLoss at z
  rw [root,root,hellBase] at z
  have em (x : ℝ) : (origin n).mass θ x = 1 := by
    have e (j : Fin n) : (origin n).term θ x j = 1 := by
      simp [Node.term,origin,Node.y,Node.z]
    simp [Node.mass,e,show (origin n).d = 1 from rfl]
  rw [em,em,em] at z
  linarith only [z]

theorem hellObserved (i : Fin n) (S : Finset (Cell n)) (t : DT n) (A : Board n) :
    observed S (hellTree i S t) A = observed S t A := by
  induction t generalizing S with
  | done => rfl
  | read k l t il it => rw [hellTree,observed,observed,il,it]

theorem hellReads (R : Scale θ r) (hv : ∀ j, |v j| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (ok : Ok ∅ q t)
    (cap : ∀ A, charge (Function.update v i ((b+c)/2)) (observed ∅ t A) ≤ H) :
    pay θ (Function.update v i b) (fun A => reads i (observed ∅ t A)) ≤
    2 * pay θ (Function.update v i c) (fun A => reads i (observed ∅ t A)) +
      4 * n * (b-c)^2 * (512 * θ * H + 32 * r^2 * n * θ^2) := by
  have hp (A : Board n) : 0 ≤ eval (hellTree i ∅ t) A := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    apply nonneg_of_mul_nonneg_right _ hn
    rw [hellEval]
    exact (hellReadsBound _ _).1
  have z := hellTest R hv hb hc (hellTreeOK ok i)
    (fun A => by rw [hellObserved]; exact cap A) hp
  rw [hellPay,hellPay]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms hellReads
end
end Matched.Center

