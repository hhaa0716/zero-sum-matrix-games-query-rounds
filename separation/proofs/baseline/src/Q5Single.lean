import Q5Pilot

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

theorem hot_equal (A : Board n) {F F' : ℕ → Path n K} (h : ∀ j<t,F' j=F j) :
    hot t A F' = hot t A F := by
  have e (i : Label n) (r j) (hj : j≤t) :
      (∑ x ∈ Ico r j, dev A (F' x) i) = ∑ x ∈ Ico r j, dev A (F x) i :=
    sum_congr rfl (fun k hk => by rw [h k ((mem_Ico.mp hk).2.trans_le hj)])
  ext i
  simp only [hot,mem_filter,mem_univ,true_and]
  constructor <;> rintro ⟨r,j,y,z,g⟩ <;> refine ⟨r,j,y,z,?_⟩
  · rwa [←e i r j z]
  rwa [e i r j z]

theorem tally_same (A : Board n) {F F' : ℕ → Path n K} (h : ∀ j<t,F' j=F j)
    (i : Label n) (r j) (hj : j≤t) : tally A F' i r j = tally A F i r j :=
  sum_congr rfl (fun k hk => by rw [h k ((mem_Ico.mp hk).2.trans_le hj)])

namespace Tuning
variable (s : Tuning T)

theorem stay (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (v : Meter t) (w z z' : ℝ) (ww : 0≤w) (y : v.kept=true)
    (safe : dev A (F t) i ≤ z'-z) :
    s.price A F i (v.go (0,false)) w z' ≤ s.price A F i v w z + s.drift w := by
  have r := s.roll v (v.go (0,false)) (by simp [Meter.go,y])
    (by simp [Meter.go,y]) (hot_inc (t:=t) A F i)
  unfold price
  linarith only [r,s.idle w ww,mul_le_mul_of_nonneg_left
    (backup_kept (d:=s.d) A F i v y safe (0,false)) ww]

theorem move (hJ : 0<J) (hK : 0<K) (ht : t<T) (i : Label n) (v : Meter t)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (S : Grid n J → Prop) (w : Grid n J → ℝ)
    (ww : ∀ a,0≤w a) (u u' : ℝ)
    (pay : ∀ a,S a → ∀ j≤t,center (board a) (F j) = Z j)
    (safe : ∀ a,S a → v.kept=true → dev (board a) (F t) i ≤ u'-u)
    (pos : ∀ a,S a → 0≤u')
    (steps : RoundBudget.star s.L+1 < RoundBudget.star s.b + k) :
    On S (1+k) s.c (fun a => s.price (board a) F i v (w a) u+s.drift (w a))
      (fun a (y : {x : Meter (t+1) // v.kept=true → x.kept=true}) =>
        s.price (board a) F i y.val (w a) u') := by
  by_cases y : v.kept=true
  · apply On.pure ⟨v.go (0,false),v.mono _⟩
    exact fun a ha => s.stay _ _ _ _ _ _ _ (ww a) y (safe a ha y)
  have nf : v.kept=false := Bool.eq_false_iff.mpr y
  apply (s.pilot hJ hK i v nf F Z S pay w ww u).bind
  intro x
  by_cases go : 1<x.val
  · apply (review_past s.cp.le s.bp s.cap hJ hK i v F Z S pay w s.pp.le ww steps).convert
      (fun ok => ⟨v.go (x.val,ok),v.mono _⟩)
    exact fun a ha ok => s.reset _ _ _ _ _ _ (ww a) (pos a ha) ht nf go x.property ok
  apply On.pure ⟨v.go (x.val,false),v.mono _⟩
  exact fun a _ => s.no_goal _ _ _ _ _ _ nf (le_of_not_gt go)

def first (b : Bool) : Meter 0 := ⟨b,0,0,le_rfl,zero_le_one⟩

theorem origin (A : Board n) (F : ℕ → Path n K) (i : Label n)
    (y : Bool) (w z : ℝ) (ww : 0≤w) (hz : 0≤z) :
    s.price A F i (first y) w z ≤ w*s.d+s.P*mark (y=true) := by
  have le := mul_le_mul_of_nonneg_left (mark_mono (P:=y=true ∧ i∉hot 0 A F)
    (fun h => h.1)) s.pp.le
  have risk : backup s.d A F i (first y) z ≤ s.d := by
    cases y
    · simp [backup,excess,tally,first]
    simp only [backup,excess,tally,first,if_true,Ico_self,sum_empty]
    exact max_le s.dp.le (by linarith [s.dp])
  simp only [price,tax,first,Nat.cast_zero,sub_self,mul_zero,zero_mul,add_zero,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left risk ww) le

#print axioms move
end Tuning
end
end Review

