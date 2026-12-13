import J5Send
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

namespace Controller
variable {σ : Type} (S : Controller n T K σ) (x : Page n K)

theorem compute {F : World n J T K → Page n K} (tree : Tree N t b x F) :
    ∀ d : Cash T K, ∀ v : σ, ∃ R : Direct.Plan n (window S t b) (Receipt n T K σ),
      ∀ A, x.done=t → d=actual T A x → v=state S A x →
        let z := F (scenario S J A)
        (Direct.paid R.ask A (window S t b):ℝ) + spent S A x ≤
          b * (fee n T K (2*N)+K) + spent S A z ∧ R.out A = recorded S A z := by
  induction tree with
  | @halt x t b _ =>
    intro d v
    refine ⟨Direct.still _ (x,d,v),fun A _ e f => ⟨?_,Prod.ext rfl (Prod.ext e f)⟩⟩
    simp only [Direct.still,Direct.paid,card_empty,sum_const_zero,Nat.cast_zero]
    exact add_le_add (by unfold fee; positivity) le_rfl
  | @node x t b ht _ P cap F _ ih =>
    intro d v
    choose R c using ih
    rw [window_add]
    refine ⟨(send S x P ht d v).bind fun z => R z.1 z.2.1 z.2.2,?_⟩
    intro A h e f
    subst d v
    let z := playOne x P ht (scenario S J A)
    have g := c z (actual T A z) (state S A z) A rfl rfl rfl
    constructor
    · rw [Direct.bind_bill,send_out S x P ht h A]
      simp only [recorded]
      push_cast
      linarith only [g.1,send_cost S x P ht h cap A]
    · simp only [Direct.Plan.bind,send_out S x P ht h A]
      exact g.2

open Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
variable [NeZero n]

theorem realize {u : Team n} (g : Tickets J T K N u) :
    ∃ (Q : Rule (Cell n) ℚ) (out : Transcript (Cell n) ℚ → Receipt n T K σ),
    ∀ A : Board n, let tr := Paper01.Adaptive.run Q (fun _ => A) (window S 0 T)
                   let x := machine g (scenario S J A)
                   (addresses tr).card = queryCount tr ∧
                   (queryCount tr:ℝ) ≤ baseCost n T K N + spent S A x ∧
                   out tr = recorded S A x := by
  obtain ⟨r,h⟩ := compute S _ g.property.choose_spec.1 (fun _ _ => 0) S.init
  obtain ⟨Q,out,p⟩ := cache r
  refine ⟨Q,out,fun A => ?_⟩
  have ini : S.init=state S A (start K u) := rfl
  have d : (fun _ _ => 0)=actual T A (start K u) := by funext i;simp [actual,wages,start]
  obtain ⟨c,o⟩ := h A rfl d ini
  refine ⟨(p A).1,(Nat.cast_le.mpr (p A).2.1).trans ?_,(p A).2.2.trans o⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans c

#print axioms compute
#print axioms realize
end Controller
end
end Review.Engine.Paired