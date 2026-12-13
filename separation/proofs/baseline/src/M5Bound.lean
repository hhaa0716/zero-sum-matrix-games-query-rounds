import Q5Plan
import W4Lottery

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable {X Y I : Type} {r k : ℕ} {p : Grid n J → ℝ}
    {f : Grid n J → X → ℝ} {g : Grid n J → Y → ℝ} {q' : ℝ}

def RunAt (r : ℕ) (q : ℝ) (p : Grid n J → ℝ) (f : Grid n J → X → ℝ) :=
  ∀ w : Grid n J → ℝ, (∀ a, 0 ≤ w a) → ∃ P : Plan n J r X,
    (∀ a, (paid P.ask a r:ℝ) ≤ q) ∧ E w (fun a => f a (P.out a)) ≤ E w p

theorem RunAt.pure (x : X) (q0 : 0 ≤ q) (h : ∀ a, f a x ≤ p a) : RunAt r q p f := by
  intro w hw
  refine ⟨⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,by simp [paid,q0],?_⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem RunAt.random [Fintype I] (μ : I → ℝ) (hp : Prob μ) (P : I → Plan n J r X)
    (cap : ∀ i a, (paid (P i).ask a r:ℝ) ≤ q)
    (h : ∀ a,E μ (fun i => f a ((P i).out a)) ≤ p a) : RunAt r q p f := by
  intro w hw
  have v : E μ (fun i => E w (fun a => f a ((P i).out a))) ≤ E w p := by
    unfold E
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    apply le_trans _ (mul_le_mul_of_nonneg_left (h a) (hw a))
    rw [E,mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  obtain ⟨i,hi⟩ := Thin.oneCell hp _ v
  exact ⟨P i,cap i,hi⟩

theorem RunAt.bind (h : RunAt r q p f)
    (step : ∀ x,RunAt k q' (fun a => f a x) g) :
    RunAt (r+k) (q+q') p g := by
  intro w hw
  obtain ⟨P,hp,pr⟩ := h w hw
  let w' (x : X) a := if P.out a = x then w a else 0
  choose F c e using fun x => step x (w' x) (fun a => ite_nonneg (hw a) le_rfl)
  refine ⟨P.bind F,fun a => ?_,le_trans ?_ pr⟩
  · simp only [Plan.bind,splice_paid,Nat.cast_add]
    exact add_le_add (hp a) (c _ a)
  · let W := univ.image P.out
    have mem a : P.out a ∈ W := mem_image_of_mem _ (mem_univ _)
    have l := sum_le_sum (s:=W) (fun x _ => e x)
    unfold E at l
    conv_rhs at l => rw [sum_comm]
    conv_lhs at l => rw [sum_comm]
    simp only [w',ite_mul,zero_mul,sum_ite_eq,mem,if_true] at l
    exact l

theorem RunAt.add (h : RunAt r q p f) (v : ℝ) :
    RunAt r q (fun a => p a+v) (fun a x => f a x+v) := by
  intro w hw
  obtain ⟨P,hp,pr⟩ := h w hw
  exact ⟨P,hp,by rw [E_add,E_add];exact add_le_add pr le_rfl⟩

theorem RunAt.mono (h : RunAt r q p f) {p' : Grid n J → ℝ} {g : Grid n J → X → ℝ}
    (h1 : ∀ a,p a≤p' a) (h2 : ∀ a x,g a x≤f a x) : RunAt r q p' g := by
  intro w hw
  obtain ⟨P,hp,pr⟩ := h w hw
  exact ⟨P,hp,le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h2 a _) (hw a))
    (pr.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hw a)))⟩

#print axioms RunAt.bind
#print axioms RunAt.random
end
end Review.Scan
