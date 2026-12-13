import Batch2Proposal

/-! Public histories are maps on a finite path space, taken on its positive
support. Refinement and all posterior identities may be evaluated at random
block endpoints. No estimate is assumed on the posterior's movement. -/
namespace Batch2
open Finset Real
noncomputable section
variable {Ω I H K : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {X P Q : Ω → I → ℝ} {F : Ω → H} {G : Ω → K}

def E (μ f : Ω → ℝ) := ∑ ω, μ ω * f ω
def Known {A : Type} (F : Ω → H) (f : Ω → A) :=
  ∀ x y, F x = F y → f x = f y

omit [Fintype Ω] in
theorem Known.comp {L : Type} {R : Ω → L} (f : Known F R) (g : Known G F) :
    Known G R := fun x y h => f x y (g x y h)

theorem E_add (μ f g : Ω → ℝ) :
    E μ (fun x => f x + g x) = E μ f + E μ g := by
  simp [E,mul_add,sum_add_distrib]

theorem E_sub (μ f g : Ω → ℝ) :
    E μ (fun x => f x - g x) = E μ f - E μ g := by
  simp [E,mul_sub,sum_sub_distrib]

theorem E_mul (μ f : Ω → ℝ) (a : ℝ) :
    E μ (fun x => a * f x) = a * E μ f := by
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intros;ring

theorem E_sum {A : Type} [Fintype A] (μ : Ω → ℝ) (f : Ω → A → ℝ) :
    E μ (fun x => ∑ a, f x a) = ∑ a, E μ (fun x => f x a) := by
  unfold E
  simp only [mul_sum]
  rw [sum_comm]

theorem E_const (hμ : Prob μ) (a : ℝ) : E μ (fun _ => a) = a := by
  rw [E,← sum_mul,hμ.2,one_mul]

theorem E_mono (hμ : Prob μ) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    E μ f ≤ E μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ.1 x)

theorem E_nn (hμ : Prob μ) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E μ f := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (h x)

structure Post (μ : Ω → ℝ) (X : Ω → I → ℝ) (F : Ω → H) (P : Ω → I → ℝ) : Prop where
  prob : ∀ x, Prob (P x)
  known : Known F P
  project : ∀ i (g : Ω → ℝ), Known F g →
    E μ (fun x => X x i * g x) = E μ (fun x => P x i * g x)

/-- Recover the posterior property from the literal conditional averages in
the fibres of a public transcript. No events of probability zero are divided by. -/
theorem of_fibres [Fintype H] [DecidableEq H] (hp : ∀ x, Prob (P x)) (hk : Known F P)
    (fib : ∀ h i, (∑ x, if F x = h then μ x * X x i else 0) =
      ∑ x, if F x = h then μ x * P x i else 0) : Post μ X F P := by
  refine ⟨hp,hk,?_⟩
  intro i g hg
  classical
  let u (h : H) := if w : ∃ x, F x = h then g w.choose else 0
  have he (x : Ω) : u (F x) = g x := by
    have w : ∃ y, F y = F x := ⟨x,rfl⟩
    simpa only [u,dif_pos w] using hg w.choose x w.choose_spec
  have rewrite (A : Ω → I → ℝ) :
      E μ (fun x => A x i*g x) =
      ∑ h, (∑ x, if F x = h then μ x * A x i else 0) * u h := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [ite_mul,he,mul_assoc]
  rw [rewrite X,rewrite P]
  exact sum_congr rfl fun h _ => congrArg (· * u h) (fib h i)

theorem tower (a : Post μ X F P) (b : Post μ X G Q) (fg : Known G F)
    (i : I) (g : Ω → ℝ) (h : Known F g) :
    E μ (fun x => Q x i * g x) = E μ (fun x => P x i * g x) :=
  (b.project i g (h.comp fg)).symm.trans (a.project i g h)

theorem support (hμ : ∀ x, 0 < μ x) (a : Post μ X F P) (b : Post μ X G Q)
    (fg : Known G F) (x : Ω) : AC (Q x) (P x) := by
  classical
  intro i hi
  let test (w : Ω) : ℝ := if P w i = 0 then 1 else 0
  have ht : Known F test := by
    intro v w hw
    simp only [test,a.known v w hw]
  have zero : E μ (fun w => P w i * test w) = 0 := by
    apply sum_eq_zero
    intro w _
    by_cases e : P w i=0 <;> simp [test,e]
  rw [← tower a b fg i test ht] at zero
  have low : μ x * (Q x i * test x) ≤ E μ (fun w => Q w i * test w) :=
    single_le_sum (f:=fun w => μ w * (Q w i * test w)) (fun w _ =>
      mul_nonneg (hμ w).le (mul_nonneg ((b.prob w).1 i) (by unfold test;split <;> norm_num)))
      (mem_univ x)
  rw [zero, show test x = 1 by simp [test,hi],mul_one] at low
  exact le_antisymm (nonpos_of_mul_nonpos_right low (hμ x)) ((b.prob x).1 i)

theorem kl_chain {z p q : I → ℝ} (hz : Prob z) (hp : Prob p) (hq : Prob q) :
    kl q p - kl q z - kl z p =
      ∑ i, (q i-z i)*(log (z i)-log (p i)) := by
  rw [kl_eq hq hp,kl_eq hq hz,kl_eq hz hp]
  simp only [sub_mul,mul_sub,sum_sub_distrib,ent]
  ring

/-- Weighted KL projection. A multiplier is allowed to depend on the
history at the intermediate time, including a freshly observed flag. -/
theorem weighted {L : Type} {A : Ω → L} {R : Ω → I → ℝ}
    (a : Post μ X A R) (b : Post μ X F P) (c : Post μ X G Q)
    (af : Known F A) (fg : Known G F) (d : Ω → ℝ) (hd : Known F d) :
    E μ (fun x => d x * kl (Q x) (R x)) =
      E μ (fun x => d x * kl (Q x) (P x)) + E μ (fun x => d x * kl (P x) (R x)) := by
  let g (i : I) (x : Ω) := d x * (log (P x i) - log (R x i))
  have hg (i : I) : Known F (g i) := by
    intro x y h
    simp only [g,hd x y h,b.known x y h,a.known x y (af x y h)]
  have h (i : I) : E μ (fun x => (Q x i-P x i)*g i x) = 0 := by
    simp only [sub_mul,E_sub,tower b c fg i (g i) (hg i),sub_self]
  have hh : E μ (fun x => ∑ i, (Q x i-P x i)*g i x) = 0 := by rw [E_sum]; simp [h]
  rw [← sub_eq_zero, ← E_add, ← E_sub,← hh]
  apply congrArg (E μ)
  funext x
  rw [← mul_add,← mul_sub,← sub_sub,kl_chain (b.prob x) (a.prob x) (c.prob x),mul_sum]
  exact sum_congr rfl (fun i _ => by unfold g;ring)

theorem entropy_step (a : Post μ X F P) (b : Post μ X G Q) (fg : Known G F) :
    E μ (fun x => kl (Q x) (P x)) =
      E μ (fun x => ent (Q x)) - E μ (fun x => ent (P x)) := by
  have h (i : I) : E μ (fun x => Q x i * log (P x i)) =
      E μ (fun x => P x i * log (P x i)) :=
    tower a b fg i (fun x => log (P x i)) (by
      intro x y h; simp only [a.known x y h])
  have eq : E μ (fun x => ∑ i, Q x i * log (P x i)) =
      E μ (fun x => ent (P x)) := by
    unfold ent
    rw [E_sum,E_sum]
    exact sum_congr rfl (fun i _ => h i)
  simp only [fun x => kl_eq (b.prob x) (a.prob x),E_sub,eq]

#print axioms of_fibres
#print axioms support
#print axioms weighted
#print axioms entropy_step
end
end Batch2

