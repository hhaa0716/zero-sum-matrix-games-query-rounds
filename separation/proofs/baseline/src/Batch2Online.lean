import Batch2OnlineChoice
import Batch2OnlineBayes
import Batch2Decode

/-! The pathwise minimum-payoff comparator for all real payoff vectors.
The learner has a deterministic distribution determined by the strict
prefix, simultaneously for all sequences. No stochastic model is assumed. -/
namespace Batch2.Online
open Finset Real
open scoped Classical
noncomputable section

abbrev Stream (I : Type) (T : ℕ) := Fin T → I → ℝ
abbrev Outcome (I : Type) (T : ℕ) :=
  {x : Stream I T // ∀ t i, x t i ∈ Set.Icc (0:ℝ) 1}
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]

def mem (t : ℕ) (x : Stream I T) : Stream I T :=
  fun i => if i.val < t then x i else 0
def atStep (t : ℕ) (x : Stream I T) :=
  if h : t < T then x ⟨t,h⟩ else 0

omit [Fintype I] [Nonempty I] [NeZero T] in
theorem mem_known {x y : Stream I T} {t u : ℕ} (h : mem t x = mem t y) (l : u ≤ t) :
    mem u x = mem u y := by
  funext i
  by_cases e : i.val < u
  · simpa only [mem,if_pos e,if_pos (e.trans_le l)] using congrFun h i
  · simp [mem,e]

omit [Fintype I] [Nonempty I] [NeZero T] in
theorem next_known {x y : Stream I T} {t : ℕ} (ht : t < T) (h : mem (t+1) x = mem (t+1) y) :
    atStep t x = atStep t y := by
  simpa only [mem,atStep,if_pos (Nat.lt_succ_self t),dif_pos ht] using congrFun h ⟨t,ht⟩

def loss (x : Outcome I T) (z : ℕ × Stream I T → I → ℝ) :=
  ∑ t ∈ range T, ((restricted x.val).w - E (z (t,mem t x.val)) (atStep t x.val))

theorem cont (x : Outcome I T) : Continuous (loss x) := by
  unfold loss E
  fun_prop

theorem affine (x : Outcome I T) (z y : ℕ × Stream I T → I → ℝ) (a b : ℝ) (h : a+b=1) :
    loss x (a • z + b • y) = a*loss x z + b*loss x y := by
  unfold loss
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have linear : E ((a • z + b • y) (t,mem t x.val)) (atStep t x.val) =
      a*E (z (t,mem t x.val)) (atStep t x.val) + b*E (y (t,mem t x.val)) (atStep t x.val) := by
    simp only [E,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [linear]
  linarith [congrArg (fun c => c * (restricted x.val).w) h]

theorem sample (hnt : T ≤ Fintype.card I) (S : Finset (Outcome I T))
    (μ : S → ℝ) (hp : Prob μ) :
    ∃ z ∈ table (ℕ × Stream I T) I, E μ (fun a => loss a.val z) ≤
      963 * resolution (Fintype.card I) T := by
  let r := fun x : S => restricted x.val.val
  let F := fun t (x : S) => mem t x.val.val
  let v := fun t (x : S) => atStep t x.val.val
  refine prior (v:=v) (F:=F) (X:=fun x => (r x).p.val) (w:=fun x => (r x).w)
    hp (fun _ _ l _ _ e => mem_known e l) (fun x => (r x).p.property)
    (fun x => (r x).bounded x.val.property) ?_ ?_
    (fun _ ht _ _ e => next_known ht e) (NeZero.pos T) hnt
  · intro t ht x i
    simpa only [v,atStep,dif_pos ht] using x.val.property ⟨t,ht⟩ i
  · intro t ht x
    simpa only [v,atStep,dif_pos ht] using (r x).low ⟨t,ht⟩

theorem min_payoff (hnt : T ≤ Fintype.card I) :
    ∃ z : Fin T → Stream I T → I → ℝ,
    (∀ t x, Prob (z t x)) ∧
    (∀ t x y, (∀ j : Fin T, j < t → x j = y j) → z t x = z t y) ∧
    ∀ x : Stream I T, (∀ t i, x t i ∈ Set.Icc (0:ℝ) 1) →
      T * (restricted x).w - 963 * resolution (Fintype.card I) T ≤
        ∑ t, E (z t x) (x t) := by
  obtain ⟨p,hp,g⟩ := compact_rules loss _ cont affine (sample hnt)
  refine ⟨fun t x => p (t.val,mem t x),fun _ _ => hp _ (Set.mem_univ _),?_,?_⟩
  · intro t x y e
    have h : mem t x = mem t y := by
      funext j
      by_cases a : j.val < t.val
      · simp only [mem,if_pos a,e j a]
      · simp [mem,a]
    simp only [h]
  intro x hx
  have e := g ⟨x,hx⟩
  change (∑ t ∈ range T, ((restricted x).w - E (p (t,mem t x)) (atStep t x))) ≤ _ at e
  rw [← Fin.sum_univ_eq_sum_range,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at e
  have l (t : Fin T) : atStep t x = x t := dif_pos t.isLt
  simp only [l] at e
  dsimp only
  linarith

/-- Quantification over every single fixed comparison distribution,
without any need to mention a saddle-point selector in the statement. -/
theorem compare_all (hnt : T ≤ Fintype.card I) :
    ∃ z : Fin T → Stream I T → I → ℝ,
    (∀ t x, Prob (z t x)) ∧
    (∀ t x y, (∀ j : Fin T, j < t → x j = y j) → z t x = z t y) ∧
    ∀ x : Stream I T, (∀ t i, x t i ∈ Set.Icc (0:ℝ) 1) →
      ∀ p, Prob p → ∀ w : ℝ, (∀ t, w ≤ E p (x t)) →
      T*w - 963 * √((T:ℝ) * (1 + log (Fintype.card I / (T:ℝ)))) ≤
        ∑ t, E (z t x) (x t) := by
  obtain ⟨z,hz,known,bnd⟩ := min_payoff hnt
  refine ⟨z,hz,known,?_⟩
  intro x hx p hp w hw
  obtain ⟨t,e⟩ := (restricted x).opt hp
  exact (sub_le_sub (mul_le_mul_of_nonneg_left ((hw t).trans e) (Nat.cast_nonneg T)) le_rfl).trans
    (bnd x hx)

#print axioms compare_all
#print axioms sample
#print axioms min_payoff
end
end Batch2.Online

