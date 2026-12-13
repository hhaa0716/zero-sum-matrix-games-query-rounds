import Edge2Tree
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The proof integrates only performance events and actual query costs.
No measurable choice of the per-tape witnessing decision tree is used. -/
namespace Edge2
open Finset MeasureTheory
noncomputable section
variable {m n d : ℕ} {s u π : ℝ}

def allowance (s π u : ℝ) (m d : ℕ) :=
  Real.exp (-(m:ℝ)*u/48) + 2*initial s π u d

theorem onTape (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u)
    (hπ : Strict π) (bad win : Board m n → Prop) (paid : Board m n → ℝ)
    (t : Tree m n)
    (transfer : ∀ B, win B → ¬bad B → Spread d (answer B t) ∧ ∀ i, Fit s (answer B t) (B i))
    (cost : ∀ B, ((cells B t).card:ℝ) ≤ paid B) :
    let P := priorLaw m n s π
    E P (fun B => m * flag (win B) - (2/d)*paid B) ≤
      m * (allowance s π u m d + E P (fun B => flag (bad B))) := by
  intro P
  have hD : Dist P := densityDist hs hs' (fun _ => hπ)
  have le (B : Board m n) :
      flag (win B) ≤ success s d (answer B t) B + flag (bad B) := by
    unfold success
    by_cases hb : bad B
    · rw [flag_yes hb]
      exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
    rw [flag_no hb,add_zero]
    by_cases hw : win B
    · rw [flag_yes hw,flag_yes (transfer B hw hb)]
    rw [flag_no hw];exact flag_nn _
  have e := hD.mono le
  rw [E_add] at e
  have hw := expectedCost t hd hs hs' hu hπ
  change (m:ℝ) * E P _ - (2/d) * E P _ ≤ _ at hw
  rw [E_sub,E_scale,E_scale]
  unfold allowance
  have hc := hD.mono cost
  linear_combination hw + (m:ℝ) * e + (2/(d:ℝ))*hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem coinLift {α : Type} [Fintype α] (P : α → ℝ) (hP : Dist P)
    (f : α → Ω → ℝ) (integrable : ∀ x, Integrable (f x) μ)
    {A B : ℝ}
    (lo : ∀ x, A ≤ ∫ w, f x w ∂μ)
    (hi : ∀ w, E P (fun x => f x w) ≤ B) : A ≤ B := by
  have hl := hP.mono lo
  rw [hP.const] at hl
  let g := fun x w => P x * f x w
  have hg (x : α) (_ : x ∈ univ) : Integrable (g x) μ :=
    (integrable x).const_mul _
  have h : Integrable (fun w => ∑ x, g x w) μ := integrable_finsetSum _ hg
  have hle := integral_mono h (integrable_const B) hi
  rw [integral_finsetSum _ hg] at hle
  simp only [g,integral_const_mul,integral_const,probReal_univ,one_smul] at hle
  exact hl.trans hle

theorem indicator (W : Ω → Prop) (h : MeasurableSet {w | W w}) :
    Integrable (fun w => flag (W w)) μ ∧
    (∫ w, flag (W w) ∂μ) = μ.real {w | W w} := by
  have e : (fun w => flag (W w)) = ({w | W w} : Set Ω).indicator (1 : Ω → ℝ) := by
    funext w
    by_cases h' : W w <;> simp [flag,h']
  rw [e]
  exact ⟨(integrable_const (1:ℝ)).indicator h,integral_indicator_one h⟩

theorem privateCoins (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u)
    (hπ : Strict π) (bad : Board m n → Prop) (win : Board m n → Ω → Prop)
    (paid : Board m n → Ω → ℝ) {Q : ℝ}
    (meas : ∀ B, MeasurableSet {w | win B w})
    (prob : ∀ B, 2/3 ≤ μ.real {w | win B w})
    (int : ∀ B, Integrable (paid B) μ) (charge : ∀ B, (∫ w, paid B w ∂μ) ≤ Q)
    (realize : ∀ w : Ω, ∃ t : Tree m n,
      (∀ B, win B w → ¬bad B → Spread d (answer B t) ∧ ∀ i, Fit s (answer B t) (B i)) ∧
      ∀ B, ((cells B t).card:ℝ) ≤ paid B w)
    (static : allowance s π u m d +
      E (priorLaw m n s π) (fun B => flag (bad B)) ≤ 5/12) :
    (m:ℝ)*d/8 ≤ Q := by
  let P := priorLaw m n s π
  have hp : Dist P := densityDist hs hs' (fun _ => hπ)
  let f (B : Board m n) (w : Ω) := (m:ℝ)*flag (win B w) - (2/d)*paid B w
  have g (B : Board m n) := indicator (μ:=μ) (win B) (meas B)
  have hf (B : Board m n) : Integrable (f B) μ :=
    ((g B).1.const_mul _).sub ((int B).const_mul _)
  have lo (B : Board m n) : m*(2/3)-(2/d)*Q ≤ ∫ w, f B w ∂μ := by
    unfold f
    rw [integral_sub ((g B).1.const_mul _) ((int B).const_mul _),integral_const_mul,
      integral_const_mul,(g B).2]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (prob B) (by positivity))
      (mul_le_mul_of_nonneg_left (charge B) (by positivity))
  have hi (w : Ω) : E P (fun B => f B w) ≤ m*(5/12:ℝ) := by
    obtain ⟨t,tf,tc⟩ := realize w
    exact (onTape hd hs hs' hu hπ bad (fun B => win B w) (fun B => paid B w) t tf tc).trans
      (mul_le_mul_of_nonneg_left static (by positivity))
  have total := coinLift P hp f hf lo hi
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp at total
  linarith

#print axioms privateCoins
end
end Edge2
