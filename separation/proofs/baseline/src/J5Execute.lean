import J5Direct
import J5TreeCommon
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

abbrev Cash (T K : ℕ) := Fin T → Fin K → ℚ
abbrev View (n T K : ℕ) := Page n K × Cash T K

def wages (A : Board n) (t : ℕ) (f : Fin T → Entry n K) : Cash T K :=
  fun i => if i.val < t then A ∘ (f i).2 else fun _ => 0

def actual (T : ℕ) (A : Board n) (x : Page n K) : Cash T K :=
  wages A x.done (fun i => x.book i.val)

structure Screen (n T K : ℕ) where
  rounds : ℕ
  budget : ℝ
  nn : 0 ≤ budget
  call : Key n T K → Cash T K → Direct.Plan n rounds (Reply n)
  cap : ∀ k d A, (Direct.paid (call k d).ask A rounds:ℝ) ≤ budget

variable (S : Screen n T K)

def timeline (J : ℕ) (A : Board n) : World n J T K :=
  (grid J A, fun k => (S.call k (wages A (k.1.val+1) k.2)).out A)

def rate := 4096+(1+S.rounds)
def billRate (N : ℕ) := fee n T K (2*N) + (K+S.budget)

variable (x : Page n K) (P : Plan n J 4096 (Result n K)) (ht : t<T)

theorem wage_step (y : Result n K) (h : x.done=t) (A : Board n) :
    Function.update (actual T A x) (⟨t,ht⟩ : Fin T) (A ∘ y.f) =
      wages A (t+1) (key x y ht).2 := by
  funext i
  by_cases v : i.val=t
  · have e : i = ⟨t,ht⟩ := Fin.ext v
    subst i
    simp [wages,key,write]
  have ne : i ≠ ⟨t,ht⟩ := fun hh => v (congrArg Fin.val hh)
  have ee : i.val<t+1 ↔ i.val<t := by omega
  simp only [Function.update_of_ne ne,actual,wages,h,ee,key,write,Function.update_of_ne v]

def Direct.Plan.map {r : ℕ} {X Y : Type} (P : Direct.Plan n r X) (f : X → Y) :
    Direct.Plan n r Y := ⟨P.ask,fun a => f (P.out a),P.step,fun _ _ e => congrArg f (P.obs _ _ e)⟩

def junction (d : Cash T K) : Direct.Plan n (rate S) (View n T K) :=
  (Direct.lift P).bind fun y => (Direct.pay y.f).bind fun z =>
    let d' := Function.update d (⟨t,ht⟩ : Fin T) z
    (S.call (key x y ht) d').map fun r => (advance x y r t,d')

theorem junction_cost (d : Cash T K)
    (cap : ∀ a,(paid P.ask a 4096:ℝ) ≤ fee n T K (2*N)) (A : Board n) :
    (Direct.paid (junction S x P ht d).ask A (rate S):ℝ) ≤ billRate S N := by
  unfold junction rate
  rw [Direct.bind_bill,Direct.bind_bill]
  exact add_le_add (cap (grid J A)) (add_le_add (Direct.pay_bill _ A) (S.cap _ _ A))

theorem junction_out (h : x.done=t) (A : Board n) :
    (junction S x P ht (actual T A x)).out A =
      let z := playOne x P ht (timeline S J A)
      (z,actual T A z) := by
  simp only [junction,Direct.Plan.bind,Direct.lift,Direct.pay,Direct.Plan.map]
  rw [wage_step x ht _ h]
  rfl

theorem execute {F : World n J T K → Page n K}
    (tree : Tree N t b x F) :
    ∀ d : Cash T K, ∃ R : Direct.Plan n (b*rate S) (View n T K),
      (∀ A, (Direct.paid R.ask A (b*rate S):ℝ) ≤ b*billRate S N) ∧
      ∀ A, x.done=t → d=actual T A x →
        R.out A = (F (timeline S J A),actual T A (F (timeline S J A))) := by
  induction tree with
  | @halt x t b _ =>
    intro d
    refine ⟨Direct.still _ (x,d),fun A => ?_,fun A _ e => Prod.ext rfl e⟩
    simp only [Direct.still,Direct.paid,card_empty,sum_const_zero,Nat.cast_zero]
    have := S.nn
    unfold billRate fee
    positivity
  | @node x t b ht _ P cap F _ ih =>
    intro d
    choose R c o using ih
    rw [Nat.succ_mul,add_comm (b*rate S)]
    refine ⟨(junction S x P ht d).bind fun z => R z.1 z.2,fun A => ?_,?_⟩
    · rw [Direct.bind_bill]
      apply (add_le_add (junction_cost S x P ht d cap A) (c _ _ A)).trans_eq
      push_cast;ring
    intro A h e
    subst d
    simp only [Direct.Plan.bind,junction_out S x P ht h]
    exact o _ _ A rfl rfl

#print axioms execute
end
end Review.Engine.Paired