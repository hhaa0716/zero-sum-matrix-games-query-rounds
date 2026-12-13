import J5Seed
import M5Common
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


def fee (n T K N : ℕ) : ℝ :=
  2048*((length n T:ℝ)*(proposals n+2:ℝ))^2 + (N+1:ℝ)*K

def Actor (n T K : ℕ) :=
  ∀ {J N t : ℕ}, 0<J → t<T → ∀ I : Input n, Valid N I →
    ∀ w : Grid n J → ℝ, (∀ a,0 ≤ w a) → ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ fee n T K N) ∧
      E w (fun a => if Cert T t I a (P.out a) then loss (P.out a).W else 1) ≤
        (∑ a,w a)*(loss I.W+stageRisk n K)

variable [NeZero n]
theorem sharp {d : ℕ} (hj : 0<J) (ht : 0<T) (hk : 0<K) (hK : K=2048*b)
    (hp : due n b d (speed T) ≤ 3/(n:ℝ)^2)
    (I : Input n) (hI : Ok N I) (w : Grid n J → ℝ) (hw : ∀ a,0 ≤ w a) (t : ℕ) :
    ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ 2048*((b:ℝ)*(d+2:ℝ))^2 + (N+1:ℝ)*K) ∧
      E w (fun a => if Cert T t I a (P.out a) then loss (P.out a).W else 1) ≤
        (∑ a,w a)*(loss I.W+stageRisk n K) := by
  let x : Flow n := ⟨I.W,fun _ => (0,0),True⟩
  have hx : Sound x := hI.1.1
  obtain ⟨P,pr,pc,po,pw⟩ := blocks hj hI.2.1 hI.2.2 (speed_ok ht).1 (speed_ok ht).2
    b d 2048 x hx w hw
  let F (a : Grid n J) := finish K a (P.out a)
  have vis (a l : Grid n J) (g : agree P.ask a l 4096) : F a = F l := by
    have e (j : Fin K) : play (board a) ((P.out a).f j) = play (board l) ((P.out a).f j) :=
      congrArg Rat.cast (po a l g j.val (j.isLt.trans_eq hK))
    unfold F finish center
    rw [←P.obs a l g]
    simp only [e]
  refine ⟨⟨P.ask,F,P.step,vis⟩,?_,?_⟩
  · intro a
    apply (Nat.cast_le.mpr (pc a)).trans
    unfold tariff
    rw [hK];push_cast
    exact le_of_eq (by ring)
  · have bnd : (2048:ℝ)*b*due n b d (speed T) ≤ stageRisk n K := by
      unfold stageRisk;rw [hK];push_cast
      apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2048:ℝ)*b)).trans_eq
      ring
    have ex : credit x = loss I.W := by simp [credit,x,min_eq_right hI.1.2.le]
    rw [ex,Nat.cast_ofNat] at pw
    apply le_trans _ (pw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl bnd)
      (sum_nonneg fun i _ => hw i)))
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (hw a)
    change (if Cert T t I a (F a) then loss (P.out a).W else 1) ≤ credit (P.out a)
    by_cases good : credit (P.out a) < 1
    · have run := pr a
      rw [← hK] at run
      have cert := report hj ht hk a t I rfl hx run good
      rw [if_pos cert,credit]
      split
      · exact le_min cert.2.1.2.le le_rfl
      · exact cert.2.1.2.le
    · apply le_trans _ (le_of_not_gt good)
      split
      · rename_i c;exact c.2.1.2.le
      · exact le_rfl



theorem actor (hn : 10 ≤ log n) (ht : 0<T)
    (hl : 100*log n ≤ (n:ℝ)^((1:ℝ)/80)) (hu : (T:ℝ) ≤ 65*(n:ℝ)^((1:ℝ)/2)) :
    Actor n T (size n T) := by
  have v : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have r := (scale hn v ht hl hu).2
  have kp := (stage_length hn ht).1
  intro J N t hJ _ I hi w hw
  choose u mem using hi.2.1
  let p : Grid n J → ℝ := fun a => w (atGrid u a)
  obtain ⟨P,budget,risk⟩ := sharp hJ ht kp rfl r _ (ok u I hi.1 mem hi.2.2) p (fun _ => hw _) t
  refine ⟨plan u P,fun a => ?_,?_⟩
  · simp only [plan,bill]
    exact budget _
  let f (a : Grid n J) :=
    if Cert T t (moveI u I) a (P.out a) then loss (P.out a).W else 1
  have e : (∑ a,p a) = ∑ a,w a := Equiv.sum_comp (perm u) w
  have eq : E p f = E w (fun a => f (atGrid u a)) := by
    unfold E
    have eq := Equiv.sum_comp (perm u) (fun a => p a*f a)
    rw [←eq]
    exact sum_congr rfl fun a _ => by
      change w (atGrid u (atGrid u a)) * f (atGrid u a) = _
      rw [grid_twice]
  change E p f ≤ (∑ a,p a)*(loss (moveW u I.W)+stageRisk n (size n T)) at risk
  rw [e,eq,loss_move] at risk
  apply le_trans _ risk
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  change (if Cert T t I a (moveR u (P.out (atGrid u a))) then
      loss (moveW u (P.out (atGrid u a)).W) else 1) ≤ _
  rw [loss_move]
  simp only [f]
  split
  next hgood =>
    split
    · exact le_rfl
    · exact (loss_move u _).symm.le.trans hgood.2.1.2.le
  next hbad =>
    split
    next h => exact (hbad (cert u I a _ h)).elim
    next => exact le_rfl


#print axioms sharp
#print axioms actor
end
end Review.Engine.Paired