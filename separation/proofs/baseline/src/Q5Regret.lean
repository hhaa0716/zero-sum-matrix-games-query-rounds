import Batch2Randomized

namespace Review
open Batch2 Real Finset Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
namespace PaperOnline
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]

abbrev Streams (I : Type) (T : ℕ) := Online.Stream I T
abbrev Policy (I : Type) [Fintype I] (T : ℕ) :=
  (t : Fin T) → (Fin t.val → I → ℝ) → Mix I

def prefixBefore (V : Streams I T) (t : Fin T) : Fin t.val → I → ℝ :=
  fun j => V ⟨j.val,j.isLt.trans t.isLt⟩

def reward (p : Policy I T) (V : Streams I T) :=
  ∑ t, mean (p t (prefixBefore V t)) (V t)

def benchmark (V : Streams I T) :=
  sSup (Set.range fun x : Mix I => univ.inf' univ_nonempty (fun t => mean x (V t)))

theorem benchmark_eq (V : Streams I T) : benchmark V = (restricted V).w := by
  let a := restricted V
  let U := fun x : Mix I => univ.inf' univ_nonempty (fun t => mean x (V t))
  have high (x : Mix I) : U x ≤ a.w := by
    obtain ⟨t,g⟩ := a.opt x.property
    exact (inf'_le _ (mem_univ t)).trans g
  have low : a.w ≤ U a.p := le_inf' _ _ (fun t _ => a.low t)
  have y : IsGreatest (Set.range U) a.w := by
    refine ⟨⟨a.p,le_antisymm (high _) low⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact high x
  exact y.csSup_eq

def scale (n T : ℕ) := √((T:ℝ)*log (exp 1*n/T))

omit [Fintype I] [Nonempty I] [NeZero T] in
theorem scale_eq (n T : ℕ) (hn : 0<n) (ht : 0<T) : scale n T = resolution n T := by
  rw [scale,resolution,mul_div_assoc,log_mul (exp_pos _).ne' (by positivity),log_exp]

theorem lemma9 (ht : T≤Fintype.card I) :
    ∃ p : Policy I T, ∀ V : Streams I T, (∀ t i,V t i ∈ Set.Icc (0:ℝ) 1) →
      T*benchmark V - 1000*scale (Fintype.card I) T ≤ reward p V := by
  obtain ⟨z,hz,past,g⟩ := Online.min_payoff ht
  let fill (t : Fin T) (x : Fin t.val → I → ℝ) :=
    fun j : Fin T => if h : j<t then x ⟨j.val,h⟩ else 0
  let p : Policy I T := fun t x => ⟨z t (fill t x),hz _ _⟩
  refine ⟨p,?_⟩
  intro V hv
  have y (t : Fin T) : (p t (prefixBefore V t)).val = z t V := by
    apply past
    intro j hj
    simp only [fill,dif_pos hj,prefixBefore]
  have eq : reward p V = ∑ t,E (z t V) (V t) := by
    simp only [reward,mean,E,y]
  rw [eq,benchmark_eq,scale_eq _ _ Fintype.card_pos (NeZero.pos _)]
  linarith [g V hv,show 0≤resolution (Fintype.card I) T from sqrt_nonneg _]

open MeasureTheory

theorem proposition21 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Policy I T)
    (hm : ∀ (t : Fin T) (x : Fin t.val → I → ℝ) (i : I),
      AEStronglyMeasurable (fun ω => (p ω t x).val i) μ)
    (hn : 2 ≤ Fintype.card I) (ht : T ≤ Fintype.card I) :
    ∃ V : Streams I T, (∀ t i,V t i ∈ Set.Icc (0:ℝ) 1) ∧
      min (T:ℝ) (scale (Fintype.card I) T)/512 ≤ T*benchmark V - ∫ ω,reward (p ω) V ∂μ := by
  let z : Ω → Fin T → Online.Stream I T → I → ℝ :=
    fun ω t V => (p ω t (prefixBefore V t)).val
  have rule (ω) : Lower.Rule (z ω) := by
    refine ⟨fun t V => (p ω t (prefixBefore V t)).property,?_⟩
    intro t V U h
    have e : prefixBefore V t = prefixBefore U t := by
      funext j
      exact h _ j.isLt
    simp only [z,e]
  obtain ⟨V,v,g⟩ := Lower.randomized μ z rule (fun t V i => hm _ (prefixBefore V t) i) hn ht
  refine ⟨V,v,?_⟩
  rw [benchmark_eq,scale_eq _ _ Fintype.card_pos (NeZero.pos _)]
  exact g

#print axioms benchmark_eq
#print axioms lemma9
#print axioms proposition21
end PaperOnline
end
end Review

