import Q5Regret
import B6Time

/-! Direct Theorem 8 analysis. For any finite probability space with the
    two prescribed conditional marginals, two deterministic policies
    bound the width of the actual restricted-game certificate. The only
    input about the sampling law needed below is conditional on the two
    currently announced mixtures. Independence is sufficient, not necessary.
    No block simulation or posterior update is used in this proof. -/
namespace Review.Manuscript.Direct
open Batch2 PaperOnline Real Finset Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {I Ω : Type} [Fintype I] [Nonempty I] [Fintype Ω]
variable {T : ℕ} [NeZero T] {μ : Ω → ℝ}

def rows (A : I → I → ℝ) (c : Fin T → I) : Streams I T :=
  fun t i => A i (c t)
def cols (A : I → I → ℝ) (r : Fin T → I) : Streams I T :=
  fun t j => 1 - A (r t) j
def cert (A : I → I → ℝ) (r c : Fin T → I) : State I I :=
  decode r c (rows A c) (cols A r)

theorem cert_sound (A : I → I → ℝ) (r c : Fin T → I) :
    sound A (cert A r c) := decode_sound A (fun _ _ => rfl) (fun _ _ => rfl)

theorem cert_nonneg (A : I → I → ℝ) (r c : Fin T → I) :
    0 ≤ width (cert A r c) := by
  have h := (output_guarantee (cert_sound A r c) (le_refl (width (cert A r c)))).2
  linarith only [(abs_nonneg _).trans h]

def play (p : Policy I T) (V : Streams I T) (t : Fin T) :=
  p t (prefixBefore V t)

def Marginal (μ : Ω → ℝ) (z : Ω → I) (x y : Ω → Mix I) : Prop :=
  ∀ f : Mix I → Mix I → I → ℝ,
    E μ (fun w => f (x w) (y w) (z w)) =
    E μ (fun w => E (x w).val (f (x w) (y w)))

def Law (μ : Ω → ℝ) (A : I → I → ℝ) (p : Policy I T) (r c : Ω → Fin T → I) : Prop :=
  ∀ t, let x := fun w => play p (rows A (c w)) t
       let y := fun w => play p (cols A (r w)) t
       Marginal μ (fun w => r w t) x y ∧ Marginal μ (fun w => c w t) y x

omit [Nonempty I] [NeZero T] in
theorem step (hm : Prob μ) (A : I → I → ℝ)
    {r c : Ω → I} {x y : Ω → Mix I}
    (hr : Marginal μ r x y) (hc : Marginal μ c y x) :
    E μ (fun w => mean (x w) (fun i => A i (c w)) + mean (y w) (fun j => 1-A (r w) j)) = 1 := by
  let fc := fun (_ a : Mix I) j => E a.val (fun i => A i j)
  let fr := fun (_ b : Mix I) i => E b.val (fun j => 1-A i j)
  change E μ (fun w => fc (y w) (x w) (c w) + fr (x w) (y w) (r w)) = 1
  rw [E_add,hc fc,hr fr,← E_add]
  apply Eq.trans _ (E_const hm 1)
  apply congrArg (E μ)
  funext w
  have id (i : I) : fr (x w) (y w) i = 1-E (y w).val (A i) := by
    unfold fr
    rw [E_sub,E_const (y w).property]
  rw [show fr (x w) (y w) = fun i => 1-E (y w).val (A i) from funext id]
  unfold fc
  rw [E_sub,E_const (x w).property,exchange (y w).val (x w).val (fun j i => A i j)]
  ring

omit [Nonempty I] [NeZero T] in
theorem reward_sum (hm : Prob μ) {A : I → I → ℝ} {p : Policy I T}
    {r c : Ω → Fin T → I} (h : Law μ A p r c) :
    E μ (fun w => reward p (rows A (c w)) + reward p (cols A (r w))) = T := by
  simp only [PaperOnline.reward, ← sum_add_distrib]
  rw [E_sum]
  calc
    _ = ∑ _t : Fin T, (1:ℝ) := by
      apply sum_congr rfl
      intro t _
      exact step hm A (h t).1 (h t).2
    _ = _ := by simp

theorem direct (ht : T ≤ Fintype.card I) :
    ∃ p : Policy I T, ∀ A : I → I → ℝ, (∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ), Prob μ →
      ∀ r c : Ω → Fin T → I, Law μ A p r c →
      T * E μ (fun w => width (cert A (r w) (c w))) ≤
        2000 * PaperOnline.scale (Fintype.card I) T := by
  obtain ⟨p,hp⟩ := lemma9 ht
  refine ⟨p,?_⟩
  intro A ha Ω _ μ hm r c h
  have path (w : Ω) : (T:ℝ) + T * width (cert A (r w) (c w)) -
      2000 * PaperOnline.scale (Fintype.card I) T ≤
      reward p (rows A (c w)) + reward p (cols A (r w)) := by
    have h₁ := hp (rows A (c w)) (fun t i => ha i (c w t))
    have h₂ := hp (cols A (r w)) (fun t j => by
      obtain ⟨l,u⟩ := ha (r w t) j
      change 1 - A (r w t) j ∈ Set.Icc (0:ℝ) 1
      exact ⟨by linarith,by linarith⟩)
    rw [benchmark_eq] at h₁ h₂
    change (T:ℝ) + T * ((restricted (rows A (c w))).w - (1-(restricted (cols A (r w))).w)) -
      2000 * PaperOnline.scale (Fintype.card I) T ≤ _
    linarith only [h₁,h₂]
  have both := E_mono hm path
  rw [reward_sum hm h,E_sub,E_add,E_const hm,E_const hm,E_mul] at both
  linarith only [both]

#print axioms direct
end
end Review.Manuscript.Direct