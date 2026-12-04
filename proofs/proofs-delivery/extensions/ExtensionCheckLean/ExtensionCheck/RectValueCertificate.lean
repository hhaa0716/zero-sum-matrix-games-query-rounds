import ExtensionCheck.RectDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Appendix K.3 rectangular family. A puncture at one candidate address
selects the certified game value through the public class of that column. -/
namespace Paper01.ExtensionCheck.RectValueCertificate
open Finset RectDual
noncomputable section
variable {I J U : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq U]

/-- The ordinary candidate block has a single full row before puncturing. -/
def base (S : J → Finset U) (i : I) : I ⊕ U → J ⊕ (Unit ⊕ U) → ℚ
  | .inl r, .inl _ => if r = i then 1 else 0
  | .inr u, .inl c => if u ∈ S c then 1 else 0
  | .inl r, .inr (.inl _) => if r = i then 1 else 0
  | .inr _, .inr (.inl _) => 0
  | .inl _, .inr (.inr _) => 0
  | .inr u, .inr (.inr t) => if u = t then 0 else 1

def board (S : J → Finset U) (i : I) (j : J)
    (r : I ⊕ U) (c : J ⊕ (Unit ⊕ U)) : ℚ :=
  if r = .inl i ∧ c = .inl j then 0 else base S i r c

theorem agree (S : J → Finset U) (i : I) (j : J) (r : I ⊕ U) (c : J ⊕ (Unit ⊕ U))
    (h : (r,c) ≠ (.inl i,.inl j)) : board S i j r c = base S i r c :=
  if_neg (fun ⟨hr,hc⟩ => h (Prod.ext hr hc))

theorem binary (S : J → Finset U) (i : I) (j : J) (r : I ⊕ U) (c : J ⊕ (Unit ⊕ U)) :
    board S i j r c = 0 ∨ board S i j r c = 1 := by
  unfold board
  split
  · exact Or.inl rfl
  · rcases r with r | u <;> rcases c with c | (_ | t) <;> simp [base] <;> tauto

def value (k : ℕ) : ℝ := (k : ℝ) / (2 * k + 1)

private def atom {T : Type*} [DecidableEq T] (b r : T) : ℝ := if b = r then 1 else 0

private theorem dot_atom {T : Type*} [Fintype T] [DecidableEq T] (b : T) (f : T → ℝ) :
    ∑ r, atom b r * f r = f b := by classical simp [atom, ite_mul]

private def mass {T : Type*} [DecidableEq T] (S : Finset U) (b e : T) (g : U → T)
    (r : T) : ℝ :=
  (S.card : ℝ) * atom b r + atom e r + ∑ u ∈ S, atom (g u) r

omit [DecidableEq U] in
private theorem dot_mass {T : Type*} [Fintype T] [DecidableEq T] (S : Finset U)
    (b e : T) (g : U → T) (f : T → ℝ) :
    ∑ r, mass S b e g r * f r = S.card * f b + f e + ∑ u ∈ S, f (g u) := by
  simp only [mass, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, dot_atom, sum_mul]
  rw [sum_comm]
  simp only [dot_atom]

private def mix {T : Type*} [Fintype T] [DecidableEq T] (S : Finset U)
    (b e : T) (g : U → T) : Mix T := by
  refine ⟨fun r => mass S b e g r / (2 * S.card + 1), ?_, ?_⟩
  · intro r
    have h (x : T) : 0 ≤ atom x r := by unfold atom; split <;> norm_num
    unfold mass
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _))
      (h _)) (sum_nonneg (fun u _ => h (g u)))) (by positivity)
  · simp only [div_eq_mul_inv, ← sum_mul]
    have ht := dot_mass S b e g (fun _ => 1)
    simp at ht
    rw [ht]
    rw [← div_eq_mul_inv]
    apply (div_eq_one_iff_eq (by positivity)).2
    ring

omit [DecidableEq U] in
private theorem mean_mix {T : Type*} [Fintype T] [DecidableEq T] (S : Finset U)
    (b e : T) (g : U → T) (f : T → ℝ) :
    mean (mix S b e g) f = (S.card * f b + f e + ∑ u ∈ S, f (g u)) / (2*S.card+1) := by
  change ∑ r, (mass S b e g r / _) * f r = _
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul, dot_mass]

private theorem sum_complement (C : Finset U) (t : U) :
    ∑ u ∈ C, (if u = t then (0:ℝ) else 1) =
    (C.card : ℝ) - (if t ∈ C then 1 else 0) := by
  have eqn (u : U) : (if u = t then (0:ℝ) else 1) = 1 - (if u = t then 1 else 0) := by
    split <;> norm_num
  simp [eqn, sum_sub_distrib]

/-- The hidden column may have any public set of auxiliary ones, provided one
spare auxiliary row remains. No nesting of the classes is needed. -/
theorem certified_value [Fintype I] [Fintype J] [Fintype U] (S : J → Finset U)
    (i : I) (j : J) (u₀ : U) (hu : u₀ ∉ S j) :
    HasValue (fun r c => (board S i j r c : ℝ)) (value (S j).card) := by
  let x : Mix (I ⊕ U) := mix (S j) (.inl i) (.inr u₀) Sum.inr
  let y : Mix (J ⊕ (Unit ⊕ U)) := mix (S j) (.inr (.inl ())) (.inl j)
    (fun u => .inr (.inr u))
  refine ⟨x, y, ?_, ?_⟩
  · intro c
    rw [show x = _ from rfl, mean_mix]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change ((S j).card : ℝ) ≤ _
    rcases c with c | (_ | t)
    · by_cases hc : c = j
      · subst c
        simp [board, base, hu, apply_ite Rat.cast]
      · have nn : 0 ≤ ∑ u ∈ S j, ((if u ∈ S c then (1:ℚ) else 0):ℝ) := by
          apply sum_nonneg
          intro u _
          split <;> norm_num
        simp [board, base, hc, apply_ite Rat.cast] at nn ⊢
        split <;> linarith
    · simp [board, base]
    · simp only [board, base, 
        Sum.inr_ne_inl, and_false, if_false, apply_ite Rat.cast, Rat.cast_zero,
        Rat.cast_one, mul_zero, zero_add, sum_complement]
      by_cases ht : t ∈ S j
      · have hne : u₀ ≠ t := fun e => hu (e ▸ ht)
        simp [ht, hne]
      · by_cases he : u₀ = t <;> simp [ht, he]
  · intro r
    rw [show y = _ from rfl, mean_mix]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change _ ≤ ((S j).card : ℝ)
    rcases r with r | t
    · by_cases hr : r = i <;> simp [board, base, hr]
    · have swap (u : U) : (if t = u then (0:ℝ) else 1) = (if u = t then 0 else 1) := by
        by_cases h : t = u <;> simp [h, eq_comm]
      simp [board, base, apply_ite Rat.cast, swap, sum_complement]

/-- Relabeling the two action sets carries both witnesses into an ordinary
rectangular table without changing either pure-deviation bound. -/
theorem reindex_value {R R' C C' : Type*} [Fintype R] [Fintype R'] [Fintype C]
    [Fintype C'] {A : R → C → ℝ} {v : ℝ} (er : R ≃ R') (ec : C ≃ C')
    (hc : HasValue A v) : HasValue (fun r c => A (er.symm r) (ec.symm c)) v := by
  obtain ⟨x,y,hx,hy⟩ := hc
  let xr : Mix R' := ⟨fun r => x.val (er.symm r), fun r => x.property.1 _,
    (er.symm.sum_comp _).trans x.property.2⟩
  let yc : Mix C' := ⟨fun c => y.val (ec.symm c), fun c => y.property.1 _,
    (ec.symm.sum_comp _).trans y.property.2⟩
  refine ⟨xr, yc, ?_, ?_⟩
  · intro c
    exact (hx (ec.symm c)).trans_eq
      (er.symm.sum_comp (fun r => x.val r * A r (ec.symm c))).symm
  · intro r
    exact (ec.symm.sum_comp (fun c => y.val c * A (er.symm r) c)).trans_le (hy (er.symm r))

#print axioms reindex_value
#print axioms certified_value
end
end Paper01.ExtensionCheck.RectValueCertificate



