import M5Blocks

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}


def finish (K : ℕ) (a : Grid n J) (x : Flow n) : Result n K :=
  let f := fun j : Fin K => x.f j.val
  ⟨f,center (board a) f,x.W⟩

theorem dev_sum (A : Board n) (h : 0<K) (f : Path n K) (i : Label n) :
    dev A f i = (∑ j, gain A (f j) i)/K := by
  rw [← uniform_sum]
  obtain ⟨b,i⟩ := i
  cases b
  · rw [col_dev h]
    simp only [gain,Bool.false_eq_true,if_false,E_sub]
    rfl
  · rw [row_dev]
    simp only [gain,if_true,E_sub]
    rfl

def speed (T : ℕ) := 1/(32*T:ℝ)

theorem speed_ok (ht : 0<T) : 0 < speed T ∧ speed T ≤ 1/16 := by
  have l : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  exact ⟨by unfold speed; positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem report (h : 0<J) (ht : 0<T) (hk : 0<K) (a : Grid n J) (t : ℕ)
    (I : Input n) {x y : Flow n}
    (w : x.W=I.W) (hx : Sound x) (u : Run (speed T) I.S (board a) 0 x K y)
    (l : credit y < 1) : Cert T t I a (finish K a y) := by
  have cl : loss y.W < 1 := by
    unfold credit at l
    split at l
    · exact (min_lt_iff.mp l).resolve_left (lt_irrefl _)
    · exact False.elim ((lt_irrefl _) l)
  refine ⟨rfl,⟨u.sound hx,cl⟩,?_,?_⟩
  · intro i hi
    have e := u.interval hx (speed_ok ht).1 (speed_ok ht).2 h i hi
    rw [w] at e
    simp only [zero_add,speed] at e
    change dev (board a) (fun j : Fin K => y.f j.val) i ≤
      token T K (t+1) y.W i - token T K t I.W i
    rw [dev_sum _ hk,Fin.sum_univ_eq_sum_range (fun j => gain (board a) (y.f j) i)]
    unfold token
    push_cast
    have tp : 0 < (T:ℝ) := by positivity
    have kp : 0 < (K:ℝ) := by positivity
    field_simp at e ⊢
    linarith
  · intro j
    simpa only [on,finish,zero_add] using u.active j.isLt

variable [NeZero n]

theorem stage {d : ℕ} (hj : 0<J) (ht : 0<T) (hk : 0<K) (hK : K=2048*b)
    (hc : (b*(d+2))^2 ≤ n*T)
    (hp : due n b d (speed T) ≤ 3/(n:ℝ)^2)
    (I : Input n) (hI : Ok N I) (w : Grid n J → ℝ) (hw : ∀ a,0 ≤ w a) (t : ℕ) :
    ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ stageCost n T K N) ∧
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
    have c : ((b:ℝ)*(d+2:ℝ))^2 ≤ n*(T:ℝ) := by exact_mod_cast hc
    unfold tariff stageCost
    rw [hK];push_cast
    linarith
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

#print axioms report
#print axioms stage
end
end Review.Engine
