import M5Proposal

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

variable {x y u : Flow n} {S : Team n} {k l : ℕ} {A : Board n}
inductive Run (η : ℝ) (S : Team n) (A : Board n) (t : ℕ) (x : Flow n) : ℕ → Flow n → Prop
| nil : Run η S A t x 0 x
| add {d : ℕ} {v : Flow n} (h : Run η S A t x d v) (c : Cell n) (hc : on S c) :
    Run η S A t x (d+1) (move η S A (t+d) v c)

theorem Run.plus (a : Run η S A t x k y) (b : Run η S A (t+k) y l u) :
    Run η S A t x (k+l) u := by
  induction b with
  | nil => exact a
  | add h c hc ih => rw [Nat.add_assoc t];exact .add ih c hc

theorem Run.sound (a : Run η S A t x k y) (h : Sound x) : Sound y := by
  cases a
  · exact h
  · exact soundMove _ _ _ _ _ _ 

theorem Run.near {a : Grid n J} (u : Run η S (board a) t x k y)
    (hx : Sound x) (he : 0<η) (hu : η≤1/16) (hj : 0<J) (hk : k≤b) :
    Near x y (5/4*η*b) := by
  suffices Near x y (5/4*η*k) from fun i => (this i).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))
  clear hk
  induction u with
  | nil => intro i;simp
  | @add k y h c _ ih =>
    intro i
    have a1 := track (h.sound hx) he hu hj a S c i
    have a2 := abs_le.mp (ih i)
    simp only [move,Nat.cast_succ]
    rw [abs_le]
    constructor <;> linarith [a1.1,a1.2.1,a2.1,a2.2]

theorem Run.fixed (u : Run η S A t x k y) {j : ℕ} (hj : j<t) : y.f j=x.f j := by
  induction u with
  | nil => rfl
  | add _ _ _ ih => exact (Function.update_of_ne (by omega) _ _).trans ih

theorem Run.active (u : Run η S A t x k y) {j : ℕ} (hj : j<k) : on S (y.f (t+j)) := by
  induction u with
  | nil => omega
  | @add k y h c hc ih =>
    simp only [move]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · rw [Function.update_of_ne (by omega)];exact ih l
    · rw [Function.update_self];exact hc

theorem Run.interval {a : Grid n J} (u : Run η S (board a) t x k y)
    (hx : Sound x) (he : 0<η) (hu : η≤1/16) (hj : 0<J) (i : Label n) (hi : i∈S) :
    log (x.W i) + η*(∑ j ∈ range k, gain (board a) (y.f (t+j)) i) - 2*η^2*k ≤ log (y.W i) := by
  induction u with
  | nil => simp
  | @add k y h c hc ih =>
    simp only [move,sum_range_succ,Function.update_self,Nat.cast_succ]
    have eq : (∑ j ∈ range k, gain (board a) (Function.update y.f (t+k) c (t+j)) i) =
        ∑ j ∈ range k, gain (board a) (y.f (t+j)) i :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (by have := mem_range.mp hj;omega)]
    rw [eq]
    linarith [(track (h.sound hx) he hu hj a S c i).2.2 hi]

def shown (t k : ℕ) (y : Flow n) (S : Team n) :=
  ((range k) ×ˢ S).image (fun z => Thin.hit (y.f (t+z.1)) z.2) ∪
  (range k).image (fun j => y.f (t+j))

theorem shown_le (t k : ℕ) (y : Flow n) (S : Team n) :
    (shown t k y S).card ≤ (S.card+1)*k := by
  unfold shown
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_product,card_range];exact le_of_eq (by ring)

theorem eq_gain {A B : Board n} {c : Cell n} {i : Label n}
    (a : A c=B c) (b : A (Thin.hit c i)=B (Thin.hit c i)) : gain A c i=gain B c i := by
  have l : play A c = play B c := congrArg Rat.cast a
  have r : play A (Thin.hit c i) = play B (Thin.hit c i) := congrArg Rat.cast b
  simp only [gain,l,r]

theorem Run.agree {B : Board n} (a : Run η S A t x k y) (b : Run η S B t x k u)
    (f : ∀ j<k, y.f (t+j)=u.f (t+j))
    (v : ∀ j<k, ∀ i ∈ S, gain A (y.f (t+j)) i = gain B (y.f (t+j)) i) :
    y.W=u.W ∧ y.ok=u.ok := by
  induction a generalizing u with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | @add k y h c hc ih =>
    cases b with
    | @add _ z g d hd =>
      have cd := f k (Nat.lt_succ_self _)
      simp only [move,Function.update_self] at cd
      subst d
      obtain ⟨we,oe⟩ := ih g (fun j hj => by
        have w := f j (Nat.lt_succ_of_lt hj)
        simpa only [move,Function.update_of_ne (show t+j≠t+k by omega)] using w)
        (fun j hj i hi => by
          have w := v j (Nat.lt_succ_of_lt hj) i hi
          simpa only [move,Function.update_of_ne (show t+j≠t+k by omega)] using w)
      constructor
      · funext i
        simp only [move,nextW,mass,we]
        by_cases hi : i∈S
        · have eg := v k (by omega) i hi
          simp only [move,Function.update_self] at eg
          rw [eg]
        · simp [hi]
      · simp only [move,oe,we]

theorem Run.same {B : Board n} (a : Run η S A t x k y) (b : Run η S B t x k u)
    (f : y.f=u.f) (v : ∀ c ∈ shown t k y S, A c=B c) : y = u := by
  have e := a.agree b (fun j _ => by rw [f]) fun j hj i hi =>
    eq_gain (v _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hj))))
      (v _ (mem_union_left _ (mem_image_of_mem _
        (show (j,i) ∈ range k ×ˢ S from mem_product.mpr ⟨mem_range.mpr hj,hi⟩))))
  cases y;cases u
  rw [Flow.mk.injEq]
  exact ⟨e.1,f,e.2⟩

#print axioms Run.same
#print axioms Run.interval
end
end Review.Engine
