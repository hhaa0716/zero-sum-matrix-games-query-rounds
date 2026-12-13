import Batch2Prefix

/-! Two oracle consequences of the pathwise online guarantee. -/
namespace Batch2.Apps
open Finset Lower
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]
variable {z : Fin T → Online.Stream I T → I → ℝ}

def radius (n T : ℕ) := 963 * resolution n T / T

structure Learner (z : Fin T → Online.Stream I T → I → ℝ) : Prop extends Rule z where
  compare : ∀ V : Online.Stream I T, (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) →
    T * (restricted V).w - 963 * resolution (Fintype.card I) T ≤ ∑ t, E (z t V) (V t)

theorem learner (hnt : T ≤ Fintype.card I) :
    ∃ z : Fin T → Online.Stream I T → I → ℝ, Learner z := by
  obtain ⟨z,p,c,l⟩ := Online.min_payoff hnt
  exact ⟨z,⟨⟨p,c⟩,l⟩⟩

omit [Nonempty I] [NeZero T] in
theorem feedback (hz : Rule z) (oracle : Fin T → (I → ℝ) → I → ℝ) :
    ∃ V : Online.Stream I T, ∀ t, V t = oracle t (z t V) := by
  have build (b : ℕ) (h : b ≤ T) :
      ∃ V : Online.Stream I T, ∀ t : Fin T, t.val < b → V t = oracle t (z t V) := by
    induction b with
    | zero => exact ⟨0,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
    | succ b ih =>
      obtain ⟨V,e⟩ := ih (by omega)
      let t : Fin T := ⟨b,h⟩
      let W := Function.update V t (oracle t (z t V))
      have old (i : Fin T) (hi : i.val < b) : W i = V i :=
        Function.update_of_ne (ne_of_lt (show i < t from hi)) _ _
      refine ⟨W,?_⟩
      intro i hi
      have fixed := hz.past i W V (fun j hj => old j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))
      rw [fixed]
      by_cases eq : i=t
      · subst i;exact Function.update_self _ _ _
      · have lt : i.val < b := lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun q => eq (Fin.ext q))
        exact (old _ lt).trans (e _ lt)
  obtain ⟨V,e⟩ := build T le_rfl
  exact ⟨V,fun t => e t t.isLt⟩

theorem margins (hz : Learner z) (u : Fin T → (I → ℝ) → I → ℝ) (γ : ℝ)
    (box : ∀ t x, Prob x → ∀ i, u t x i ∈ Set.Icc (0:ℝ) 1)
    (floor : ∀ t x, Prob x → γ ≤ E x (u t x)) :
    ∃ (V : Online.Stream I T) (q : Fin T → ℝ), Prob q ∧
      (∀ t i, V t i = 1 - u t (z t V) i) ∧
      γ ≤ (∑ t, E (z t V) (u t (z t V)))/T ∧
      ∀ i, (∑ t, E (z t V) (u t (z t V)))/T - radius (Fintype.card I) T ≤
        E q (fun t => u t (z t V) i) := by
  obtain ⟨V,e⟩ := feedback hz.toRule (fun t x i => 1-u t x i)
  let U := fun t => u t (z t V)
  have valid (t : Fin T) (i : I) : V t i ∈ Set.Icc (0:ℝ) 1 := by
    have b := box t _ (hz.valid t V) i
    rw [e t];constructor <;> linarith [b.1,b.2]
  have tp : (0:ℝ)<T := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨V,(restricted V).q.val,(restricted V).q.property,fun t => congrFun (e t),?_,?_⟩
  · rw [le_div_iff₀ tp]
    have s := sum_le_sum (s:=univ) (fun t _ => floor t _ (hz.valid t V))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at s
    exact s
  intro i
  have low := hz.compare V valid
  have eq (t : Fin T) : E (z t V) (V t) = 1-E (z t V) (U t) := by
    rw [e t,E_sub,E_const (hz.valid _ _)]
  simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at low
  have high := (restricted V).high i
  have eh (t : Fin T) : V t i = 1-U t i := congrFun (e t) i
  simp only [eh,E_sub,E_const (restricted V).q.property] at high
  unfold radius
  rw [← sub_div,div_le_iff₀ tp]
  unfold U at *
  linarith [mul_le_mul_of_nonneg_left high tp.le]

def signal (x g : I → ℝ) (i : I) := ((2 + E x g) - g i)/4

omit [Nonempty I] in
theorem signal_E {x p g : I → ℝ} (hp : Prob p) :
    E p (signal x g) = (2+E x g-E p g)/4 := by
  simp only [E,signal,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]

omit [Nonempty I] in
theorem signal_unit {x g : I → ℝ} (hx : Prob x) (bound : ∀ i, |g i| ≤ 1) (i : I) :
    signal x g i ∈ Set.Icc (0:ℝ) 1 := by
  have lo := E_mono hx (fun i => (abs_le.mp (bound i)).1)
  have hi := E_mono hx (fun i => (abs_le.mp (bound i)).2)
  rw [E_const hx] at lo hi
  unfold signal
  constructor <;> linarith [abs_le.mp (bound i)]

theorem optimization (hz : Learner z) (f : (I → ℝ) → ℝ)
    (g : (I → ℝ) → I → ℝ)
    (bounded : ∀ x, Prob x → ∀ i, |g x i| ≤ 1)
    (gradient : ∀ x, Prob x → ∀ y, Prob y → f x + E y (g x) - E x (g x) ≤ f y) :
    ∃ (V : Online.Stream I T) (j : Fin T),
      (∀ t, V t = signal (z t V) (g (z t V))) ∧
      (∀ t, f (z j V) ≤ f (z t V)) ∧
      ∀ y, Prob y → f (z j V) ≤ f y + 4*radius (Fintype.card I) T := by
  obtain ⟨V,e⟩ := feedback hz.toRule (fun _ x => signal x (g x))
  obtain ⟨j,_,best⟩ := exists_min_image univ (fun t => f (z t V)) univ_nonempty
  refine ⟨V,j,e,fun t => best t (mem_univ _),?_⟩
  intro y hy
  have valid (t : Fin T) (i : I) : V t i ∈ Set.Icc (0:ℝ) 1 := by
    rw [e t];exact signal_unit (hz.valid t V) (bounded _ (hz.valid t V)) i
  have low := hz.compare V valid
  have eq (t : Fin T) : E (z t V) (V t) = 1/2 := by
    rw [e t,signal_E (hz.valid _ _)];ring
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  obtain ⟨t,ht⟩ := (restricted V).opt hy
  rw [e t,signal_E hy] at ht
  have b := gradient _ (hz.valid t V) y hy
  have tp : (0:ℝ)<T := Nat.cast_pos.mpr (NeZero.pos _)
  have top : (restricted V).w ≤ 1/2 + radius (Fintype.card I) T := by
    unfold radius
    rw [← sub_le_iff_le_add',le_div_iff₀ tp]
    linarith
  linarith [best t (mem_univ _)]

#print axioms learner
#print axioms margins
#print axioms optimization
end
end Batch2.Apps

