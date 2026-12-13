import Batch2Kernel
import Batch2History
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
namespace Batch2.Filtration
open Finset Real
open scoped Classical
noncomputable section
variable {Ω I : Type} [Fintype Ω] [Fintype I] [Nonempty I]

def atom (F : ℕ → MeasurableSpace Ω) (t : ℕ) (x : Ω) : Set (Set Ω) :=
  {S | @MeasurableSet Ω (F t) S ∧ x ∈ S}

omit [Fintype Ω] in
theorem nested {F : ℕ → MeasurableSpace Ω} (h : Monotone F) (s t : ℕ) (st : s≤t) :
    Known (atom F t) (atom F s) := by
  intro x y xy
  ext S
  constructor
  · rintro ⟨a,b⟩
    have u : S ∈ atom F t x := ⟨h st S a,b⟩
    rw [xy] at u
    exact ⟨a,u.2⟩
  rintro ⟨a,b⟩
  have u : S ∈ atom F t y := ⟨h st S a,b⟩
  rw [←xy] at u
  exact ⟨a,u.2⟩

omit [Fintype Ω] in
theorem level {Y : Type} {F : ℕ → MeasurableSpace Ω} {t : ℕ} {f : Ω → Y}
    (u : ∀ y, @MeasurableSet Ω (F t) {x | f x=y}) : Known (atom F t) f := by
  intro a b h
  have g : {x | f x=f a} ∈ atom F t a := ⟨u _,rfl⟩
  rw [h] at g
  exact Eq.symm g.2

theorem finite_kernel {μ : Ω → ℝ} (hμ : Prob μ) (F : ℕ → MeasurableSpace Ω)
    (hf : Monotone F) (T : ℕ) (ht : 0<T) (hn : T≤Fintype.card I) :
    ∃ P, Kernel μ (atom F) P T ∧
      ∀ v : ℕ → Ω → I → ℝ, (∀ t<T, ∀ y i, v t y i ∈ Set.Icc (0:ℝ) 1) →
        (∀ t<T, ∀ z, @MeasurableSet Ω (F (t+1)) {x | v t x=z}) →
        ∀ (X : Ω → I → ℝ) (w : Ω → ℝ), (∀ x, Prob (X x)) → (∀ x, w x ∈ Set.Icc (0:ℝ) 1) →
        (∀ t<T, ∀ x, w x ≤ E (X x) (v t x)) →
        E μ (deficit P v T X w) ≤ 962*√((T:ℝ)*(1+log (Fintype.card I/(T:ℝ)))) := by
  obtain ⟨P,k⟩ := kernel_from_range hμ T (nested hf)
  refine ⟨P,k,?_⟩
  intro v b a X w p q r
  exact kernel_bound k b (fun t u => level (a t u)) p q r ht hn

#print axioms finite_kernel
end
end Batch2.Filtration
