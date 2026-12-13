import W4Extend
import W4Loss
import W4Weights
import W4Lottery
import W4Accept

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)
variable {P} {J t k : ℕ} {I : Type}

variable [Fintype I] [Nonempty I] {a : I → Grid n J} {x : I → Match P}
abbrev boards (a : I → Grid n J) (i : I) := board (a i)

omit [Nonempty I] [Fintype I] in
theorem clip (h : 0<J) (r : ∀ i, Reach P (board (a i)) t (x i))
    (U : BlockParam P) (hk : k≤U.B) (ht : t+k≤M)
    (v : ShowGame n) (hs : ∀ i, see P (x i)=v)
    (F : Frame (boards a) x k U.K) (i : I) :
    let z := see P (F.y i)
    let q := fun c => baseProb v c * accept U v z c
    Prob (baseProb v) ∧ (∀ c, 0≤accept U v z c ∧ accept U v z c ≤1) ∧
      (U.δ ≤ ∑ c, q c) ∧ ∑ c, q c * mix P (board (a i)) (t+k) (F.y i) c ≤ 0 := by
  have y := (F.path i).follow (r i)
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := eligible U h (r i) y hk (F.path i)
  rw [←hs i]
  obtain ⟨p,m,d,e⟩ := accept_ok U (see P (x i)) (see P (F.y i)) s1 s2 s3 s4 s5 s6
  exact ⟨p,m,d,y.average h ht _ (fun c => mul_nonneg (p.1 c) (m c).1) (e _)⟩

omit [NeZero n] [Nonempty I] in
theorem pick_bit (P : Param n M s) (f : I → Bool → ℝ) (w : I → ℝ) :
    ∃ z, (∑ i, w i * f i z) ≤ ∑ i, w i*(P.p*f i true+(1-P.p)*f i false) := by
  let Q := fun z => ∑ i, w i * f i z
  have eq : (∑ i, w i*(P.p*f i true+(1-P.p)*f i false)) =
      P.p * Q true + (1-P.p)*Q false := by
    unfold Q
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  rcases le_total (Q true) (Q false) with h|h
  · exact ⟨true,show Q true ≤ _ by linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr P.pu)]⟩
  exact ⟨false,show Q false ≤ _ by linarith [mul_le_mul_of_nonneg_left h P.hp.le]⟩

set_option maxHeartbeats 800000 in
theorem extend_one (h : 0<J) (r : ∀ i, Reach P (board (a i)) t (x i))
    (U : BlockParam P) (hk : k≤U.B) (ht : t+k≤M)
    (v : ShowGame n) (hs : ∀ i, see P (x i)=v) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : Frame (boards a) x k U.K) :
    ∃ D : Frame (boards a) x (k+1) U.K, ∑ i, w i *
      (capLoss P (board (a i)) (t+k+1) (D.y i) -
       capLoss P (board (a i)) (t+k) (F.y i)) ≤ (∑ i, w i)*(1/(32*M)) := by
  let R := fun i => accept U v (see P (F.y i))
  let g := fun i => mix P (board (a i)) (t+k) (F.y i)
  have q := clip h r U hk ht v hs F
  obtain ⟨L,f,len,mem,know,e⟩ := lottery U.K (baseProb v) R g w
    (q (Classical.arbitrary I)).1 (fun i => (q i).2.1)
    (fun i c => ((F.path i).follow (r i)).mix_small h ht c) hw U.dl U.du
    (fun i => (q i).2.2.2) (fun i => (q i).2.2.1)
  obtain ⟨z,l⟩ := pick_bit P (fun i => changeAt P (board (a i)) (t+k) (F.y i) (f i)) w
  let d := fun i => (f i,z)
  have u (i j) (p : sameOn (boards a i) (boards a j) (rectangle (F.area ∪ L))) : d i=d j :=
    Prod.ext (F.predict (U:=U) (v:=v) L f know i j p) rfl
  refine ⟨F.grow L len d mem u,?_⟩
  have b := l.trans e
  rw [mul_comm (∑ i, w i)]
  exact le_trans b (mul_le_mul_of_nonneg_right U.loss (sum_nonneg fun i _ => hw i))

set_option maxHeartbeats 600000 in
theorem make_frames (U : BlockParam P) (h : 0<J)
    (r : ∀ i, Reach P (board (a i)) t (x i)) (hk : k≤U.B) (ht : t+k≤M)
    (v : ShowGame n) (hs : ∀ i, see P (x i)=v) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ F : Frame (fun i => board (a i)) x k U.K, ∑ i, w i *
      (capLoss P (board (a i)) (t+k) (F.y i) -
       capLoss P (board (a i)) t (x i)) ≤ (∑ i, w i)*((k:ℝ)/(32*M)) := by
  induction k with
  | zero =>
    refine ⟨Frame.empty _ x _ (fun i j => (hs i).trans (hs j).symm),?_⟩
    simp [Frame.empty]
  | succ k ih =>
    obtain ⟨F,e⟩ := ih (by omega) (by omega)
    obtain ⟨D,b⟩ := extend_one h r U (by omega : k ≤ U.B) (by omega) v hs w hw F
    refine ⟨D,?_⟩
    have step := add_le_add b e
    rw [← sum_add_distrib,← mul_add] at step
    refine le_trans ?_ (step.trans_eq ?_)
    · exact le_of_eq (sum_congr rfl fun _ _ => by rw [←mul_add,sub_add_sub_cancel,←Nat.add_assoc])
    · push_cast;ring

#print axioms make_frames
#print axioms clip
#print axioms extend_one
end
end Thin

