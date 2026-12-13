import M5Frame

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

variable {S : Team n} {k d : ℕ} {x : Flow n}

def Sheet.script (B : Sheet J η S t x d k) : Plan n J 2 (Flow n) where
  ask a j := if j=0 then rectangle B.L else shown t k (B.y a) S
  out := B.y
  step := by
    intro i hi a b h
    by_cases z : i=0
    · simp [z]
    · have r : sameOn (board a) (board b) (rectangle B.L) :=
        fun c hc => h 0 (by omega) c (by simp [hc])
      have f := (B.visible _ (Subset.refl _) a b r).1
      simp only [shown,f]
  obs := by
    intro a b h
    have r : sameOn (board a) (board b) (rectangle B.L) :=
      fun c hc => h 0 (by decide) c (by simp [hc])
    exact (B.run a).same (B.run b) (B.visible _ (Subset.refl _) a b r).1
      fun c hc => h 1 (by decide) c (by simpa)

def tariff (k d N : ℕ) := (k*(d+2))^2+(N+1)*k
def due (n b d : ℕ) (η : ℝ) := 2*n/(n:ℝ)^4+(1-exp (-(4*(5/4*η*b))))^d

theorem Sheet.charged (B : Sheet J η S t x d k) (a : Grid n J) (h : S.card≤N) :
    paid B.script.ask a 2 ≤ tariff k d N := by
  have l : (rectangle B.L).card ≤ (k*(d+2))^2 := by
    unfold rectangle
    rw [card_product,sq]
    exact Nat.mul_le_mul (card_image_le.trans B.count) (card_image_le.trans B.count)
  have r := (shown_le t k (B.y a) S).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1))
  simpa [paid,sum_range_succ,script,tariff] using (Nat.add_le_add l r)

variable [NeZero n]

theorem blocks (h : 0<J) (hs : ∀ b,(b,0) ∈ S) (sz : S.card≤N)
    (he : 0<η) (hu : η≤1/16) (b d : ℕ) (k : ℕ)
    (x : Flow n) (hx : Sound x) (w : Grid n J → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ P : Plan n J (2*k) (Flow n),
      (∀ a, Run η S (board a) 0 x (k*b) (P.out a)) ∧
      (∀ a, paid P.ask a (2*k) ≤ k*tariff b d N) ∧
      (∀ a l, agree P.ask a l (2*k) → ∀ j < k*b, board a ((P.out a).f j) = board l ((P.out a).f j)) ∧
      E w (fun a => credit (P.out a)) ≤
        (∑ a,w a)*(credit x + k*b*due n b d η) := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_mul,Nat.cast_zero,add_zero]
    refine ⟨Plan.pure x,fun _ => .nil,by simp [paid],by simp,?_⟩
    simp [Plan.pure,E,←sum_mul]
  | succ k ih =>
    obtain ⟨P,pr,pc,obs,ph⟩ := ih
    let w' (v : Flow n) (a : Grid n J) := if P.out a=v then w a else 0
    let initial (v : Flow n) := if Sound v then v else x
    have initial_ok v : Sound (initial v) := by unfold initial;split <;> assumption
    have ie (a) : initial (P.out a) = P.out a := if_pos ((pr a).sound hx)
    choose B H using fun v => sheet h hs (initial_ok v) he hu (w' v)
      (fun a => ite_nonneg (hw a) le_rfl) (0+k*b) d (le_refl b)
    let Q := P.bind fun v => (B v).script
    rw [Nat.mul_succ,Nat.succ_mul k b,Nat.succ_mul k (tariff b d N)]
    refine ⟨Q,?_,?_,?_,?_⟩
    · intro a
      apply (pr a).plus
      have p := (B (P.out a)).run a
      conv at p => arg 5; rw [ie]
      exact p
    · intro a
      simp only [Q,Plan.bind,splice_paid]
      exact Nat.add_le_add (pc a) ((B (P.out a)).charged a sz)
    · intro a l agree0 j hj
      have v : agree (splice P.ask (fun a => (B (P.out a)).script.ask a) (2*k)) a l (2*k+2) := agree0
      by_cases z : j < k*b
      · have e : (Q.out a).f j = (P.out a).f j :=
          ((B (P.out a)).run a).fixed (by omega) |>.trans (by rw [ie])
        rw [e]; exact obs a l (splice_old v) j z
      · have jsub : j-k*b<b := by omega
        apply splice_rest v 1 (by decide)
        change _ ∈ (B (P.out a)).script.ask a 1
        simp only [Sheet.script,one_ne_zero,if_false,shown]
        exact mem_union_right _ (mem_image.mpr ⟨j-k*b,mem_range.mpr jsub,by
          rw [show 0+k*b+(j-k*b)=j by omega];rfl⟩)
    · let W := univ.image P.out
      have mem a : P.out a ∈ W := mem_image_of_mem _ (mem_univ _)
      have total := sum_le_sum (s:=W) (fun v _ => H v)
      unfold E at total ph ⊢
      simp only [sum_mul] at total
      rw [sum_comm,sum_comm (s:=W)] at total
      simp only [w',ite_mul,zero_mul,sum_ite_eq,mem,if_true,ie] at total
      change (∑ a,w a * credit (Q.out a)) ≤
        ∑ a, w a * (credit (P.out a)+b*due n b d η) at total
      simp only [mul_add,sum_add_distrib,←sum_mul] at total
      push_cast
      linarith only [total,ph]

#print axioms blocks
end
end Review.Engine
