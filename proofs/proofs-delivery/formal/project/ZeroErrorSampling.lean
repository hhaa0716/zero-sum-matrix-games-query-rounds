import ZeroError
import SamplingNet

/-! Conditional sampling and expected backup cost for the §5 verifier.
The two empirical strategies are drawn from the candidate's actual weights.
The input solver's failure bound is kept separate from the two new samples. -/

namespace Paper01.Upper.ZeroError

open Finset IntervalSolver MeasureTheory ProbabilityTheory SamplingNet
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def empiricalMix [DecidableEq I] {k : ℕ} (hk : 0 < k) (a : Fin k → I) : Mix I :=
  ⟨fun i => ∑ t, if a t = i then (1/(k:ℝ)) else 0, by
    constructor
    · intro i
      apply sum_nonneg
      intro t _
      split <;> positivity
    · rw [sum_comm]
      simp [one_div, (Nat.cast_pos.mpr hk).ne']⟩

omit [Nonempty I] in
theorem empirical_mean [DecidableEq I] {k : ℕ} (hk : 0 < k) (a : Fin k → I) (f : I → ℝ) :
    mean (empiricalMix hk a) f = empirical f a := by
  simp only [empiricalMix, mean, Finset.sum_mul, empirical]
  rw [sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true,
    div_eq_mul_inv, ← mul_sum]
  ring

omit [Nonempty I] in
theorem empirical_support [DecidableEq I] {k : ℕ} (hk : 0 < k) (a : Fin k → I)
    {i : I} (hi : 0 < (empiricalMix hk a).val i) : ∃ t, a t = i := by
  by_contra! h
  simp [empiricalMix, h] at hi

/-- The complete list of distinct cells needed for the one verification batch. -/
def checkBatch [DecidableEq I] [DecidableEq J] {k : ℕ}
    (a : Fin k → I) (b : Fin k → J) : Finset (I × J) :=
  (univ.image a).product univ ∪ univ.product (univ.image b)

omit [Nonempty I] [Nonempty J] in
theorem checkBatch_card [DecidableEq I] [DecidableEq J] {k : ℕ}
    (a : Fin k → I) (b : Fin k → J) :
    (checkBatch a b).card ≤ k * Fintype.card J + Fintype.card I * k := by
  have ha : (univ.image a).card ≤ k := by simpa using (card_image_le (f := a) (s := univ))
  have hb : (univ.image b).card ≤ k := by simpa using (card_image_le (f := b) (s := univ))
  calc
    _ ≤ _ := card_union_le _ _
    _ = (univ.image a).card * Fintype.card J + Fintype.card I * (univ.image b).card := by simp
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left _ hb)

theorem verification_query_local [DecidableEq I] [DecidableEq J] {k : ℕ} (hk : 0 < k)
    (a : Fin k → I) (b : Fin k → J) (A A' : I → J → ℝ)
    (agree : ∀ p ∈ checkBatch a b, A p.1 p.2 = A' p.1 p.2) :
    lo A (empiricalMix hk a) = lo A' (empiricalMix hk a) ∧
    hi A (empiricalMix hk b) = hi A' (empiricalMix hk b) := by
  apply observed_lines_suffice
  · intro i h j
    obtain ⟨t,rfl⟩ := empirical_support hk a h
    exact agree (a t,j) (mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem a (mem_univ t),mem_univ j⟩))
  · intro j h i
    obtain ⟨t,rfl⟩ := empirical_support hk b h
    exact agree (i,b t) (mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem b (mem_univ t)⟩))

def mixPMF (x : Mix I) : PMF I :=
  PMF.ofFintype (fun i => ENNReal.ofReal (x.val i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => x.property.1 i), x.property.2]; simp)

variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace J] [MeasurableSingletonClass J]

def empiricalBad [DecidableEq I] {k : ℕ} (hk : 0 < k) (x : Mix I)
    (f : J → I → ℝ) (r : ℝ) : Set (Fin k → I) :=
  {a | ∃ j, r ≤ |mean (empiricalMix hk a) (f j) - mean x (f j)|}

omit [Nonempty I] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The marks here are simultaneous over every pure action of the opponent. -/
theorem empirical_bad_prob [DecidableEq I] {k : ℕ} (hk : 0 < k)
    (x : Mix I) (f : J → I → ℝ) (unit : ∀ j i, f j i ∈ Set.Icc (0:ℝ) 1)
    (r ξ : ℝ) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (budget : Real.log (2*(Fintype.card J : ℝ)/ξ) ≤ 2*k*r^2) :
    (sampleLaw (mixPMF x).toMeasure k).real (empiricalBad hk x f r) ≤ ξ := by
  have tail := uniform_tail_of_log_budget (mixPMF x).toMeasure hk f
    (fun _ => measurable_of_finite _) 0 1 r ξ zero_lt_one hr hξ
    (by simpa using unit) (by simpa using budget)
  simp only [empiricalBad, empirical_mean]
  simpa [mean, PMF.integral_eq_sum, mixPMF, ENNReal.toReal_ofReal, x.property.1] using tail

/-- Once the inner candidate is fixed and good, the probability of paying
for full-table verification is at most 2ξ under the genuine joint IID law. -/
theorem backup_conditional [DecidableEq I] [DecidableEq J] {k : ℕ} (hk : 0 < k)
    (A : I → J → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Mix I) (y : Mix J) (s ξ : ℝ) (hs : 0 ≤ s) (hξ : 0 < ξ)
    (inner : fullGap A x y ≤ s/2)
    (budgetI : Real.log (2*(Fintype.card I:ℝ)/ξ) ≤ 2*k*(s/4)^2)
    (budgetJ : Real.log (2*(Fintype.card J:ℝ)/ξ) ≤ 2*k*(s/4)^2) :
    let μ := sampleLaw (mixPMF x).toMeasure k
    let ν := sampleLaw (mixPMF y).toMeasure k
    (μ.prod ν).real {ab | s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)} ≤ 2*ξ := by
  let μ := sampleLaw (mixPMF x).toMeasure k
  let ν := sampleLaw (mixPMF y).toMeasure k
  let badI := empiricalBad hk x (fun j i => A i j) (s/4)
  let badJ := empiricalBad hk y A (s/4)
  have h₁ : μ.real badI ≤ ξ := empirical_bad_prob hk x _ (fun j i => unit i j) _ _ (by positivity) hξ budgetJ
  have h₂ : ν.real badJ ≤ ξ := empirical_bad_prob hk y _ unit _ _ (by positivity) hξ budgetI
  have incl : {ab : (Fin k → I) × (Fin k → J) |
      s < fullGap A (empiricalMix hk ab.1) (empiricalMix hk ab.2)} ⊆
      (badI ×ˢ Set.univ) ∪ (Set.univ ×ˢ badJ) := by
    intro ab hab
    by_contra! h
    have noI : ab.1 ∉ badI := fun h' => h (Or.inl ⟨h', Set.mem_univ _⟩)
    have noJ : ab.2 ∉ badJ := fun h' => h (Or.inr ⟨Set.mem_univ _, h'⟩)
    exact (not_lt_of_ge (empirical_accept A s x _ y _ inner
      (fun j => (lt_of_not_ge (fun hj => noI ⟨j,hj⟩)).le)
      (fun i => (lt_of_not_ge (fun hi' => noJ ⟨i,hi'⟩)).le))) hab
  apply (measureReal_mono (μ := μ.prod ν) incl).trans
  apply (measureReal_union_le _ _).trans
  simpa [μ,ν] using (show μ.real badI + ν.real badJ ≤ 2*ξ by linarith)

/-- Expectation over the inner solver's terminal records. Its candidate is
accurate except on total mass ξ. On each successful record its *conditional*
backup probability is at most 2ξ; no independence of the inner decisions is
needed. Full-table backup therefore contributes at most 3*n²*ξ in expectation. -/
theorem expected_backup {W : Type*} [Fintype W] (weight prob : W → ℝ)
    (fail : Finset W) (n : ℕ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (nw : ∀ w, 0 ≤ weight w) (total : ∑ w, weight w = 1)
    (orig : ∑ w ∈ fail, weight w ≤ ξ)
    (onFail : ∀ w ∈ fail, prob w ≤ 1) (onGood : ∀ w ∉ fail, prob w ≤ 2*ξ) :
    (∑ w, weight w * (prob w * (n:ℝ)^2)) ≤ 3*ξ*(n:ℝ)^2 := by
  classical
  have h₁ : (∑ w ∈ fail, weight w * prob w) ≤ ξ := by
    apply LE.le.trans _ orig
    apply sum_le_sum
    intro w hw
    simpa using mul_le_mul_of_nonneg_left (onFail w hw) (nw w)
  have h₂ : (∑ w ∈ failᶜ, weight w * prob w) ≤ 2*ξ := by
    calc
      _ ≤ ∑ w ∈ failᶜ, weight w * (2*ξ) := sum_le_sum
        (fun w hw => mul_le_mul_of_nonneg_left (onGood w (mem_compl.mp hw)) (nw w))
      _ = (∑ w ∈ failᶜ, weight w) * (2*ξ) := by rw [sum_mul]
      _ ≤ 1 * (2*ξ) := mul_le_mul_of_nonneg_right
        ((sum_le_univ_sum_of_nonneg (fun w => nw w)).trans_eq total) (by positivity)
      _ = _ := by ring
  have tot := sum_add_sum_compl fail (fun w => weight w * prob w)
  have h : (∑ w, weight w * prob w) ≤ 3*ξ := by linarith
  simpa only [mul_assoc, sum_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))

/-- For ζ=(2n)⁻³ the expected full-table surcharge is at most one query. -/
theorem backup_surcharge {n : ℕ} (hn : 0 < n) :
    3*(1/(2*(n:ℝ))^3)*(n:ℝ)^2 ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  field_simp
  nlinarith [sq_nonneg ((n:ℝ)-1), mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr h)]

/-- For an n-by-n input, this explicit O(log(2n)/s²) number of samples
per player supplies the logarithmic budgets of `backup_conditional`. -/
theorem verifier_sample_budget {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    let ζ := 1/(2*(n:ℝ))^3
    let k := ⌈32*Real.log (2*(n:ℝ))/s^2⌉₊
    0 < k ∧ Real.log (2*(n:ℝ)/ζ) ≤ 2*k*(s/4)^2 := by
  let b := 2*(n:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 < b := by dsimp [b]; linarith
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlog := Real.log_pos hb
  let k := ⌈32*Real.log b/s^2⌉₊
  have hk : 32*Real.log b/s^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
  refine ⟨show 0 < k by exact_mod_cast hk', ?_⟩
  change Real.log (b/(1/b^3)) ≤ 2*(k:ℝ)*(s/4)^2
  rw [show b/(1/b^3) = b^4 by simp only [one_div, div_inv_eq_mul]; ring, Real.log_pow]
  have temp := (div_le_iff₀ (sq_pos_of_pos hs)).mp hk
  linarith

#print axioms backup_conditional
#print axioms verification_query_local
#print axioms expected_backup
#print axioms backup_surcharge
#print axioms verifier_sample_budget

end
end Paper01.Upper.ZeroError
