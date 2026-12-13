import Edge2AdviceCap
import Edge2Coins

/-! Distributional transfer when even termination, measurability, and the
expected budget are guaranteed only on promised boards. In particular,
neither the prior nor any posterior is conditioned on the promise. -/
namespace Edge2.Advice
open Finset MeasureTheory
noncomputable section
variable {m n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Hard (m n d : ℕ) (P : Board m n → ℝ) (GoodInput : Board m n → Prop)
    (Test : Vec n → Board m n → Prop) (A : ℝ) :=
  0 < m ∧ 0 < d ∧ Dist P ∧ 0 ≤ A ∧
  A + E P (fun B => flag (¬GoodInput B)) ≤ 5/12 ∧
  ∀ t : Tree m n, m * E P (fun B => flag (Test (answer B t) B)) -
    (2/d) * E P (fun B => ((cells B t).card:ℝ)) ≤ m*A

theorem promised {P : Board m n → ℝ} {GoodInput : Board m n → Prop}
    {Test : Vec n → Board m n → Prop} {A : ℝ}
    (hard : Hard m n d P GoodInput Test A)
    (W : Board m n → Set Ω) (C : Board m n → Ω → ℝ) {Q : ℝ}
    (ok : ∀ B, GoodInput B → MeasurableSet (W B) ∧ 2/3 ≤ μ.real (W B) ∧
      Integrable (C B) μ ∧ (∫ w, C B w ∂μ) ≤ Q)
    (realize : ∀ w, ∃ t : Tree m n, ∀ B, GoodInput B →
      (w ∈ W B → Test (answer B t) B) ∧ ((cells B t).card:ℝ) ≤ C B w) :
    (m:ℝ)*d/128 ≤ Q := by
  classical
  obtain ⟨hm,hd,hP,hA,static,tree⟩ := hard
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ex : ∃ B, GoodInput B := by
    by_contra! h
    simp only [fun B => flag_yes (h B),hP.const] at static
    linarith
  have nn (B) (g : GoodInput B) (w : Ω) : 0 ≤ C B w := by
    obtain ⟨t,h⟩ := realize w
    exact (Nat.cast_nonneg _).trans (h B g).2
  have hq : 0 ≤ Q := by
    obtain ⟨B,h⟩ := ex
    exact (integral_nonneg (nn B h)).trans (ok B h).2.2.2
  let f : Board m n → Ω → ℝ := fun B w =>
    if GoodInput B then m * flag (w ∈ W B) - (16/d)* C B w else m
  have localBound (B : Board m n) :
      Integrable (f B) μ ∧ m*(2/3)-(16/d)*Q ≤ ∫ w, f B w ∂μ := by
    by_cases h : GoodInput B
    · obtain ⟨hm',pr,hc,cl⟩ := ok B h
      obtain ⟨hi,he⟩ := indicator (μ:=μ) (fun w => w ∈ W B) hm'
      change (∫ w, flag (w ∈ W B) ∂μ) = μ.real (W B) at he
      simp only [f,if_pos h]
      refine ⟨(hi.const_mul _).sub (hc.const_mul _),?_⟩
      rw [integral_sub (hi.const_mul _) (hc.const_mul _),integral_const_mul,he,integral_const_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left pr hp.le)
        (mul_le_mul_of_nonneg_left cl (by positivity))
    simp only [f,if_neg h]
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul]
    linarith [show 0 ≤ (16/(d:ℝ))*Q by positivity]
  have hi (w : Ω) : E P (fun B => f B w) ≤ m*(13/24:ℝ) := by
    obtain ⟨t,h⟩ := realize w
    obtain ⟨u,cap'⟩ := truncate (show 0 ≤ (m:ℝ)*d/16 by positivity) t
    have le (B : Board m n) :
        f B w ≤ m*flag (Test (answer B u) B) + m*flag (¬GoodInput B) := by
      by_cases g : GoodInput B
      · rw [flag_no (not_not.mpr g),mul_zero,add_zero]
        simp only [f,if_pos g]
        have npos : 0 ≤ 16/(d:ℝ)*C B w := mul_nonneg (by positivity) (nn B g w)
        by_cases hw : w ∈ W B
        · rw [flag_yes hw]
          by_cases small : ((cells B t).card:ℝ) ≤ (m:ℝ)*d/16
          · rw [(cap' B).2 small,flag_yes ((h B g).1 hw)]
            linarith
          have e : (m:ℝ)*d/16 ≤ C B w := (le_of_not_ge small).trans (h B g).2
          apply le_trans _ (mul_nonneg hp.le (flag_nn _))
          field_simp
          linarith
        rw [flag_no hw,mul_zero]
        exact (sub_nonpos.mpr npos).trans (mul_nonneg hp.le (flag_nn _))
      simp only [f,if_neg g,flag_yes g,mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hp.le (flag_nn _))
    have a := hP.mono le
    rw [E_add,E_scale,E_scale] at a
    have b := hP.mono (fun B => (cap' B).1)
    rw [hP.const] at b
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 2/(d:ℝ) by positivity)
    rw [show 2/(d:ℝ)*(m*d/16) = (m:ℝ)/8 by field_simp;ring] at c
    linarith only [a,c,tree u,mul_le_mul_of_nonneg_left static hp.le]
  have total := coinLift P hP f (fun B => (localBound B).1) (fun B => (localBound B).2) hi
  field_simp at total
  linarith
#print axioms promised
end
end Edge2.Advice