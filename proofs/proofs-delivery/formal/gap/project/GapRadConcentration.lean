import GapRadProduct
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-! McDiarmid's inequality for a real statistic on independent finite draws.
The product-law mean and tail probability are explicit weighted finite sums. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Paper01.GapRadProduct

namespace Paper01.GapRadConcentration

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Hoeffding's lemma with a bound on the oscillation of the statistic. -/
theorem scalar (w v : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ x y, v x - v y ≤ d) (u : ℝ) :
    (∑ x, w x * Real.exp (u * (v x - ∑ j, w j * v j))) ≤
      Real.exp (d ^ 2 * u ^ 2 / 8) := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image univ v univ_nonempty
  have hv (x) : v x ∈ Set.Icc (v b) (v b + d) := ⟨hb x (mem_univ x), by linarith [h x b]⟩
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let p : PMF α := PMF.ofFintype (fun x => ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), hs, ENNReal.ofReal_one])
  have weight (x : α) : (p x).toReal = w x := by simp [p, ENNReal.toReal_ofReal (hw x)]
  have integral_eq (f : α → ℝ) : ∫ x, f x ∂p.toMeasure = ∑ x, w x * f x := by
    simp [PMF.integral_eq_sum, weight]
  have hvm : Measurable v := fun _ _ => trivial
  have hm : AEMeasurable v p.toMeasure := hvm.aemeasurable
  have hh := (hasSubgaussianMGF_of_mem_Icc hm (ae_of_all _ hv)).mgf_le u
  rw [mgf, integral_eq, integral_eq] at hh
  convert hh using 2
  simp [Real.norm_eq_abs, abs_of_nonneg hd]
  ring

/-- Changing only coordinate i changes the statistic by at most dᵢ. -/
def BoundedDiff {k : ℕ} (d : Fin k → ℝ) (f : (Fin k → α) → ℝ) : Prop :=
  ∀ i a b, (∀ j, j ≠ i → a j = b j) → f a - f b ≤ d i

set_option maxHeartbeats 800000 in
/-- Centered moment bound, allowing different oscillations at every draw. -/
theorem mgf (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i)
    (f : (Fin k → α) → ℝ) (hf : BoundedDiff d f) (u : ℝ) :
    mean w (fun a => Real.exp (u * (f a - mean w f))) ≤
      Real.exp ((∑ i, (d i) ^ 2) * u ^ 2 / 8) := by
  classical
  induction k with
  | zero =>
    rw [mean_zero_dim, mean_zero_dim]
    simp
  | succ k ih =>
    let F (x : α) (a : Fin k → α) := f (Fin.cons x a)
    let g (x : α) := mean w (F x)
    let D := (∑ i : Fin k, d i.succ ^ 2) * u ^ 2 / 8
    have center : mean w f = ∑ x, w x * g x := mean_cons w f
    have htail (x : α) : BoundedDiff (fun i : Fin k => d i.succ) (F x) := by
      intro i a b heq
      apply hf i.succ
      intro j hji
      refine Fin.cases ?_ (fun l hl => ?_) j hji
      · simp
      · simpa only [Fin.cons_succ] using heq l (fun hl' => hl (congrArg Fin.succ hl'))
    have hhead (x y : α) : g x - g y ≤ d 0 := by
      change mean w (F x) - mean w (F y) ≤ d 0
      rw [← mean_sub]
      calc
        _ ≤ mean w (fun _ : Fin k → α => d 0) := by
          apply mean_mono w hw
          intro a
          apply hf 0
          intro j hne
          refine Fin.cases ?_ (fun i _ => ?_) j hne
          · simp
          · simp
        _ = d 0 := mean_const w hs _
    have inner (x : α) :
        mean w (fun a => Real.exp (u * (F x a - mean w f))) ≤
          Real.exp (u * (g x - mean w f)) * Real.exp D := by
      have split (a : Fin k → α) :
          Real.exp (u * (F x a - mean w f)) =
            Real.exp (u * (g x - mean w f)) * Real.exp (u * (F x a - g x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [split]
      rw [mean_mul_left]
      exact mul_le_mul_of_nonneg_left
        (ih (fun i => d i.succ) (fun i => hd i.succ) (F x) (htail x))
        (Real.exp_pos _).le
    calc
      mean w (fun a => Real.exp (u * (f a - mean w f))) =
          ∑ x, w x * mean w (fun a => Real.exp (u * (F x a - mean w f))) :=
        mean_cons w (fun a : Fin (k + 1) → α => Real.exp (u * (f a - mean w f)))
      _ ≤ ∑ x, w x * (Real.exp (u * (g x - mean w f)) * Real.exp D) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner x) (hw x)
      _ = (∑ x, w x * Real.exp (u * (g x - mean w f))) * Real.exp D := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => (mul_assoc ..).symm
      _ ≤ Real.exp (d 0 ^ 2 * u ^ 2 / 8) * Real.exp D := by
        rw [center]
        exact mul_le_mul_of_nonneg_right (scalar w g hw hs (d 0) (hd 0) hhead u) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        dsimp [D]
        ring

/-- One-sided bounded-differences tail. For example, a uniform empirical
hinge supremum with coordinate oscillations 2/k has upper tail exp(-k*t²/2). -/
theorem upper_tail (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i)
    (f : (Fin k → α) → ℝ) (hf : BoundedDiff d f)
    (hV : 0 < ∑ i, (d i) ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    mean w (fun a => if t ≤ f a - mean w f then 1 else 0) ≤
      Real.exp (-(2 * t ^ 2) / (∑ i, (d i) ^ 2)) := by
  classical
  let V := ∑ i, (d i) ^ 2
  let u := 4 * t / V
  have hu : 0 ≤ u := div_nonneg (by positivity) hV.le
  have point (a : Fin k → α) :
      (if t ≤ f a - mean w f then 1 else 0 : ℝ) ≤
        Real.exp (-(u * t)) * Real.exp (u * (f a - mean w f)) := by
    rw [← Real.exp_add]
    split_ifs with ha
    · apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left ha hu]
    · exact (Real.exp_pos _).le
  calc
    _ ≤ _ := mean_mono w hw point
    _ = _ := mean_mul_left w _ _
    _ ≤ Real.exp (-(u * t)) * Real.exp (V * u ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left (mgf w hw hs d hd f hf u) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      change -(u * t) + V * u ^ 2 / 8 = -(2 * t ^ 2) / V
      have hV' : V ≠ 0 := hV.ne'
      dsimp only [u]
      field_simp
      ring

#print axioms upper_tail

omit [Fintype α] [Nonempty α] in
/-- A finite class may maximize the empirical shortfall after seeing the
whole tape. The class cardinality does not occur in the concentration cost. -/
theorem empirical_max_diff {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (k : ℕ) (cost : Θ → α → ℝ) (m : Θ → ℝ) (B : ℝ)
    (hc : ∀ θ x y, cost θ x - cost θ y ≤ B) :
    BoundedDiff (fun _ : Fin k => B / k)
      (fun a => univ.sup' univ_nonempty (fun θ => m θ - (∑ j, cost θ (a j)) / k)) := by
  classical
  intro i a b heq
  let s (v : Fin k → α) (θ : Θ) := m θ - (∑ j, cost θ (v j)) / k
  obtain ⟨θ, _, hθ⟩ := exists_mem_eq_sup' univ_nonempty (s a)
  have hmax : s b θ ≤ univ.sup' univ_nonempty (s b) := le_sup' _ (mem_univ θ)
  change univ.sup' univ_nonempty (s a) - univ.sup' univ_nonempty (s b) ≤ _
  rw [hθ]
  have hsum : (∑ j, cost θ (b j)) - ∑ j, cost θ (a j) = cost θ (b i) - cost θ (a i) := by
    rw [← sum_sub_distrib]
    exact sum_eq_single i (fun j _ hji => by simp [heq j hji]) (by simp)
  have hdiff : s a θ - s b θ ≤ B / k := by
    dsimp only [s]
    calc
      _ = ((∑ j, cost θ (b j)) - ∑ j, cost θ (a j)) / k := by ring
      _ ≤ _ := by rw [hsum]; exact div_le_div_of_nonneg_right (hc θ (b i) (a i)) (by positivity)
  linarith

/-- A dimension-free upper tail for the finite-class empirical shortfall,
centered at its true product-law expectation. -/
theorem empirical_max_tail {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (k : ℕ) (hk : 0 < k) (cost : Θ → α → ℝ) (m : Θ → ℝ) (B : ℝ) (hB : 0 < B)
    (hc : ∀ θ x y, cost θ x - cost θ y ≤ B) (t : ℝ) (ht : 0 ≤ t) :
    let f (a : Fin k → α) := univ.sup' univ_nonempty (fun θ => m θ - (∑ j, cost θ (a j)) / k)
    mean w (fun a => if t ≤ f a - mean w f then 1 else 0) ≤
      Real.exp (-(2 * k * t ^ 2) / B ^ 2) := by
  intro f
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have V : (∑ _ : Fin k, (B / (k : ℝ)) ^ 2) = B ^ 2 / k := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hV : 0 < ∑ _ : Fin k, (B / (k : ℝ)) ^ 2 := V ▸ div_pos (sq_pos_of_pos hB) hk'
  have h := upper_tail w hw hs (fun _ => B / k) (fun _ => (div_pos hB hk').le)
    f (empirical_max_diff k cost m B hc) hV t ht
  rw [V] at h
  convert h using 2
  field_simp

#print axioms empirical_max_tail

end Paper01.GapRadConcentration
