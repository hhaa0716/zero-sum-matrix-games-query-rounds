import Batch2Policy
import Batch2Tests

namespace Batch2
open Finset Real
open scoped Classical
noncomputable section
variable {Ω H I A : Type} [Fintype Ω] [Fintype H] [Fintype I] [Fintype A]
variable {μ : Ω → ℝ} {p : A → ℝ} {F : ℕ → Ω → H}

def fibre (f : Ω → H) (h : H) (x : Ω) := decide (f x = h)
def kernel (μ : Ω → ℝ) (f : Ω → H) (h : H) := conditional μ (fibre f h)

omit [Fintype H] in
theorem kernel_prob (hμ : Prob μ) (f : Ω → H) (h : H) : Prob (kernel μ f h) :=
  (conditional_spec hμ _).1

theorem integrate_fibres (μ g u : Ω → ℝ) (f : Ω → H) :
    E μ (fun x => g x * u x) =
      ∑ h, E (restrict μ (fibre f h)) (fun x => g x * u x) := by
  unfold E
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [restrict,fibre,ite_mul]

theorem literal (hμ : Prob μ) (f : Ω → H) (g u : Ω → ℝ) (hg : Known f g) :
    E μ (fun x => g x * u x) =
      E μ (fun x => g x * E (kernel μ f (f x)) u) := by
  rw [integrate_fibres μ g u f,integrate_fibres μ g _ f]
  apply sum_congr rfl
  intro h _
  let G := if a : ∃ x, f x = h then g a.choose else 0
  have gh (x : Ω) (e : f x = h) : g x = G := by
    have a : ∃ x, f x = h := ⟨x,e⟩
    simpa only [G,dif_pos a] using hg x a.choose (e.trans a.choose_spec.symm)
  let r := restrict μ (fibre f h)
  have point (x : Ω) {a b : ℝ} (e : f x = h → a=b) : r x*a = r x*b := by
    by_cases d : f x = h
    · rw [e d]
    · simp [r,restrict,fibre,d]
  calc
    _ = ∑ x, r x * (G * u x) := by
      apply sum_congr rfl
      intro x _
      exact point x fun e => by simp only [gh x e]
    _ = G * (weight μ (fibre f h) * E (kernel μ f h) u) := by
      simp only [E,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_assoc (weight μ _),kernel,(conditional_spec hμ _).2]
      unfold r;ring
    _ = ∑ x, r x * (G * E (kernel μ f h) u) := by rw [← sum_mul];unfold r weight;ring
    _ = _ := by
      apply sum_congr rfl
      intro x _
      exact point x (fun e => by simp only [gh x e,e])

theorem kernel_of_history (hμ : Prob μ) (T : ℕ)
    (h : ∀ u v, u ≤ v → Known (F v) (F u)) :
    Kernel μ F (fun t x => kernel μ (F t) (F t x)) T :=
  ⟨hμ,h,fun t _ x => kernel_prob hμ _ _,fun t _ x y e => by simp only [e],
    fun t _ f g hg => literal hμ _ g f hg⟩

omit [Fintype H] in
theorem kernel_from_range (hμ : Prob μ) (T : ℕ)
    (h : ∀ u v, u ≤ v → Known (F v) (F u)) :
    ∃ P, Kernel μ F P T := by
  classical
  let R (t : ℕ) := Set.rangeFactorization (F t)
  let P := fun t x => kernel μ (R t) (R t x)
  refine ⟨P,hμ,h,fun t _ _ => kernel_prob hμ _ _,?_,?_⟩
  · intro t _ x y e
    exact congrArg (kernel μ (R t)) (Subtype.ext e)
  · intro t _ f g hg
    exact literal hμ (R t) g f (fun x y e => hg x y (congrArg Subtype.val e))

#print axioms kernel_from_range

/-- All reached public posterior projections at once. Only the compatible
prefix and continuation path formulae are required from the tree encoding. -/
theorem table_to_post [Nonempty I] (P : H → A → Plan H I) (hp : Prob p)
    (C : H → A → Bool) :
    ∃ v : H → I → ℝ, (∀ h, Prob (v h)) ∧
    ∀ (f : Ω → H) (μ : Ω → ℝ) (X : Ω → I → ℝ) (c : H → ℝ),
    (∀ h, (∑ x, if f x = h then μ x else 0) = ∑ a, restrict p (C h) a * c h) →
    (∀ h i, (∑ x, if f x = h then μ x * X x i else 0) =
      ∑ a, restrict p (C h) a * c h * (P h a).run v i) →
    Post μ X f (fun x => v (f x)) := by
  obtain ⟨v,hv,e⟩ := posterior_table P hp C
  refine ⟨v,hv,?_⟩
  intro f m X c mass mean
  apply of_fibres (fun x => hv _) (fun x y d => by simp only [d])
  intro h i
  rw [mean h i,e h i (c h),← sum_mul,← mass h,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases d : f x = h <;> simp [d]

#print axioms kernel_of_history
#print axioms table_to_post
end
end Batch2

