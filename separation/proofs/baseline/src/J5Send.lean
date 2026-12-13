import J5Memory
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

namespace Controller
variable {σ : Type} (S : Controller n T K σ)

abbrev Receipt (n T K : ℕ) (σ : Type) := Page n K × Cash T K × σ

def recorded (A : Board n) (x : Page n K) : Receipt n T K σ :=
  (x,actual T A x,state S A x)

def period (t : ℕ) := 4096+(1+S.delay t)

def window (t b : ℕ) := 4097*b + ∑ j∈range b, S.delay (t+j)

theorem window_add : window S t (b+1) = period S t + window S (t+1) b := by
  unfold window period
  rw [sum_range_succ']
  simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
  omega

variable (x : Page n K) (P : Plan n J 4096 (Result n K)) (ht : t<T)

def send (d : Cash T K) (v : σ) :
    Direct.Plan n (period S t) (Receipt n T K σ) :=
  (Direct.lift P).bind fun y => (Direct.pay y.f).bind fun z =>
    let d' := Function.update d (⟨t,ht⟩ : Fin T) z
    let l := (key x y ht).2
    (S.call ⟨t,ht⟩ (trim l ⟨t,ht⟩).2 d' v).map fun r => (advance x y r.1 t,d',r.2)

theorem send_out (h : x.done=t) (A : Board n) :
    (send S x P ht (actual T A x) (state S A x)).out A =
      recorded S A (playOne x P ht (scenario S J A)) := by
  simp only [send,Direct.Plan.bind,Direct.lift,Direct.pay,Direct.Plan.map]
  rw [wage_step x ht _ h]
  have old (y : Result n K) :
      (history S A (key x y ht).2 (key x y ht).1.val).1 = state S A x := by
    unfold state
    rw [h]
    exact congrArg Prod.fst (past S x y ht A)
  simp only [playOne,scenario,old,recorded]
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  have final (r : Reply n) :
      state S A (advance x (P.out (grid J A)) r t) =
      ((askAt S A (key x (P.out (grid J A)) ht).2 ⟨t,ht⟩ (state S A x)).out A).2 :=
    congrArg Prod.fst (advance_history S x _ ht h A r)
  exact (final _).symm

theorem send_cost (h : x.done=t)
    (cap : ∀ a,(paid P.ask a 4096:ℝ) ≤ fee n T K (2*N)) (A : Board n) :
    (Direct.paid (send S x P ht (actual T A x) (state S A x)).ask A (period S t):ℝ) +
      spent S A x ≤ (fee n T K (2*N)+K) + spent S A (playOne x P ht (scenario S J A)) := by
  unfold send period
  rw [Direct.bind_bill,Direct.bind_bill]
  have next (r : Reply n) : spent S A (advance x (P.out (grid J A)) r t) =
      spent S A x+Direct.paid
        (askAt S A (key x (P.out (grid J A)) ht).2 ⟨t,ht⟩ (state S A x)).ask A (S.delay t) :=
    congrArg Prod.snd (advance_history S x _ ht h A r)
  simp only [playOne,scenario,next,Direct.Plan.map,Direct.lift,Direct.pay,askAt]
  rw [wage_step x ht _ h]
  push_cast
  have c : (Direct.paid (Direct.snapAsk P) A 4096:ℝ) ≤ fee n T K (2*N) := cap (grid J A)
  have u := Direct.pay_bill (P.out (grid J A)).f A
  simp only [Direct.pay] at u
  linarith only [u,c]

#print axioms send_out
#print axioms send_cost
end Controller
end
end Review.Engine.Paired