import M5OCascade
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

def addSeed (init : Team n) (b : Fin m → Label n) :=
  init ∪ insert (true,(0:Fin n)) (insert (false,0) (univ.image b))

theorem add_ok (init : Team n) (b : Fin m → Label n) :
    init ⊆ addSeed init b ∧ (∀ a,(a,0)∈addSeed init b) ∧
    (addSeed init b).card ≤ init.card+(m+2) := by
  refine ⟨subset_union_left,?_,(card_union_le ..).trans (Nat.add_le_add le_rfl ?_)⟩
  · intro a; cases a <;> simp [addSeed]
  · have l : (univ.image b).card ≤ m := card_image_le.trans (by simp)
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right l 1)) 1)

theorem outside (init : Team n) (B : Board n)
    (h : (T+1:ℝ)*exp (T*K*(2*log n) - m*(H/(2*n))) ≤ e) :
    E (tuple m (lawLabel n)) (fun b => mark (¬Cover T K H B (addSeed init b))) ≤ e := by
  let U (x : Tape n T K) := hot x.1.val B (pad x)
  have y := miss_union (m:=m) (H:=H) U
  rw [tape_card,mul_assoc,← Real.exp_add,neg_mul,←sub_eq_add_neg] at y
  apply le_trans _ (y.trans h)
  apply E_mono (iid_prob probLabel m)
  intro b
  apply mark_mono
  unfold Cover
  push Not
  rintro ⟨t,ht,f,good,large⟩
  obtain ⟨x,hx⟩ := repr_hot B f ht
  refine ⟨x,by unfold U;rw [← hx];exact large,fun j hj => ?_⟩
  unfold U at hj
  rw [← hx] at hj
  obtain ⟨r,s,g,l,c⟩ := (mem_filter.mp hj).2
  have mem : b j ∈ addSeed init b := mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ _))))
  linarith [good _ mem r s g l]

variable {Y : Type}
theorem guarantee (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (hk : 0<K)
    (hn : 2≤n) (op : Staged n T K)
    (h : (T+1:ℝ)*exp (T*K*(2*log n) - m*(H/(2*n))) ≤ e)
    (C : chooser n T K N) (R : External Y n T K W)
    (D init : Team n) (A : Board n) (ha : ∀ c,A c∈Set.Icc (0:ℚ) 1)
    (y : (Fin m → Label n) → Y) :
    E (tuple m (lawLabel n)) (fun b =>
      fail C R H D (addSeed init b) A T 0 (fresh (addSeed init b) K) (y b)) ≤
      e+reserve n K T W+T*(1/n) := by
  have wp : 0<W := by linarith
  have nn := remaining n K T hw
  have p := iid_prob (probLabel (n:=n)) m
  let B := board (grid T A)
  let f (b) := mark (¬Cover T K H B (addSeed init (m:=m) b))
  apply le_trans (b:=E (tuple m (lawLabel n)) (fun b => f b+reserve n K T W+T*(1/n)))
  · apply E_mono p
    intro b
    by_cases g : Cover T K H B (addSeed init b)
    swap
    · apply le_trans (fail_le hk _ _)
      simp only [f,mark,if_pos g]
      exact (le_add_of_nonneg_right nn).trans (le_add_of_nonneg_right (by positivity))
    let u := addSeed init b
    have l := start (D:=D) op hn g
    have c : credit T 0 W H D u (grid T A) (fresh u K) ≤ 2*n/(n:ℝ)^4+2/W^4 := by
      rw [credit,if_pos l]
      exact (min_le_right ..).trans (add_le_add (Channel.loss_one n).le (fresh_energy _ _ _ hw _ _ _))
    apply (cascade hw hh hu hp hk op ha _ (Nat.zero_le _)).trans
    apply (add_le_add c le_rfl).trans
    unfold reserve rate
    linarith only [show 0≤f b from mark_nn _]
  · rw [E_add,E_add,E_const p,E_const p]
    exact add_le_add (add_le_add (outside init B h) le_rfl) le_rfl

#print axioms add_ok
#print axioms guarantee
end OpenRule
end
end Review.Scan

