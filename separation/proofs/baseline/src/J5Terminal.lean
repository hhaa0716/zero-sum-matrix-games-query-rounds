import J5Audit
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

namespace Controller
open Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm MeasureTheory Bandit
variable [NeZero n] {σ β Γ : Type} [Fintype β] [Fintype Γ]

abbrev Coin (T K N : ℕ) (U : β → Team n) (Γ : Type) :=
  (z : β) × Γ × Tickets K T K N (U z)

variable {U : β → Team n} {prior : β → ℝ} (μ : Γ → ℝ)
def coinMass (U : β → Team n) (prior : β → ℝ)
    (p : ∀ z, Tickets K T K N (U z) → ℝ) (g : Coin T K N U Γ) : ℝ :=
  prior g.1 * (μ g.2.1*p g.1 g.2.2)

theorem weighted (U : β → Team n) (prior : β → ℝ) (p : ∀ z, Tickets K T K N (U z) → ℝ)
    (f : Coin T K N U Γ → ℝ) :
    E (coinMass μ U prior p) f = E prior (fun z => E μ (fun d => E (p z)
      (fun g => f ⟨z,d,g⟩))) := by
  unfold E
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,coinMass,mul_sum,mul_assoc]

theorem probability (hμ : Prob μ) (p0 : Prob prior)
    (p : ∀ z, Tickets K T K N (U z) → ℝ) (hp : ∀ z, Prob (p z)) :
    Prob (coinMass μ U prior p) := by
  refine ⟨fun g => mul_nonneg (p0.1 _) (mul_nonneg (hμ.1 _) ((hp _).1 _)),?_⟩
  have h := weighted μ U prior p (fun _ => 1)
  simp only [fun z => E_const (hp z) 1,E_const hμ,E_const p0] at h
  simpa [E] using h

def publicLog (v : Receipt n T K σ) :=
  (v.1.done,journal T v.1,v.2.1,v.2.2)

def deliver (N : ℕ) (v : Receipt n T K σ) :=
  if overflow N v.1 then none else some (publicLog v)

def Certified (S : Controller n T K σ) (N : ℕ) (u : Team n) (H : ℝ)
    (A : Board n) (v : Receipt n T K σ) :=
  let x := v.1
  Logbook S A N u x ∧ x.done≤T ∧ (x.done<T → x.active=false ∨ overflow N x) ∧
  (0<T → fit N u → 0<x.done) ∧
  (∀ j : Fin T, j.val<x.done → ∀ k, v.2.1 j k=A (paths x j k)) ∧
  Intervals A x ∧
  (∀ t≤x.done, ((Engine.hot t A (paths x)).card:ℝ) ≤ H)

theorem certify (S : Controller n T K σ) (A : Board n) (u : Team n)
    (v : Receipt n T K σ) (h : Correct S N u H A v.1) (o : v=recorded S A v.1) :
    Certified S N u H A v := by
  obtain ⟨first,t,stop,positive⟩ := stopped S A h
  refine ⟨first,t,stop,positive,?_,h.2⟩
  intro j hj k
  have paid : v.2.1=actual T A v.1 := congrArg (fun v => v.2.1) o
  rw [paid]
  exact paid_exact A v.1 j hj k

theorem finish (h : Interactive N T K U prior H q e) (hμ : Prob μ)
    (S : β → Γ → Controller n T K σ) :
    let Ω := Coin T K N U Γ
    letI : MeasurableSpace Ω := ⊤
    ∃ (ν : Measure Ω), IsProbabilityMeasure ν ∧
    ∃ (Q : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → Receipt n T K σ),
    ∀ A : Board n,
      let ctrl := fun g : Ω => S g.1 g.2.1
      let tr := fun g => Paper01.Adaptive.run (Q g) (fun _ => A) (window (ctrl g) 0 T)
      let v := fun g => out g (tr g)
      (∀ g, (addresses (tr g)).card=queryCount (tr g) ∧
         (queryCount (tr g):ℝ) ≤ q + spent (ctrl g) A (v g).1 ∧
         (overflow N (v g).1 → deliver N (v g)=none) ∧
         (¬overflow N (v g).1 → deliver N (v g)=some (publicLog (v g)))) ∧
      ((∀ c,A c ∈ Set.Icc (0:ℚ) 1) →
         1-e ≤ ν.real {g | Certified (ctrl g) N (U g.1) H A (v g)}) := by
  obtain ⟨p0,p,hp,good⟩ := h
  obtain ⟨Q,out,ok⟩ := good σ Γ μ hμ S
  have law := probability μ hμ p0 p hp
  let Ω := Coin T K N U Γ
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  refine ⟨(coins law).toMeasure,inferInstance,fun g => Q g.1 g.2.1 g.2.2,
    fun g => out g.1 g.2.1 g.2.2,fun A => ⟨fun g => ?_,fun hA => ?_⟩⟩
  · have z := (ok A).1 g.1 g.2.1 g.2.2
    exact ⟨z.1,z.2.1,fun y => if_pos y,fun y => if_neg y⟩
  let ctrl (g : Ω) := S g.1 g.2.1
  let v (g : Ω) := out g.1 g.2.1 g.2.2
    (Paper01.Adaptive.run (Q g.1 g.2.1 g.2.2) (fun _ => A) (window (ctrl g) 0 T))
  let f (g : Ω) := mark (¬ Correct (ctrl g) N (U g.1) H A (v g).1)
  have small : E (coinMass μ U prior p) f ≤ e := by
    rw [weighted]
    exact (ok A).2 hA
  apply chanceReal law _ _ small
  · intro g bad
    exact if_pos (fun c => bad
      (certify (ctrl g) A _ (v g) c ((ok A).1 g.1 g.2.1 g.2.2).2.2))
  · intro g
    unfold f mark
    split <;> norm_num

#print axioms finish
end Controller
end
end Review.Engine.Paired