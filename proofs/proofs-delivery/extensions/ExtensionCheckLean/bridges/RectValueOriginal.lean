import ExtensionCheck.RectValueCertificate
import RectValueCounting
import IntervalSolver
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Appendix K.3: an ordinary randomized one-batch estimator on binary rational
matrices, tested against the actual maximin value at accuracy s/2. -/
namespace Paper01.ExtensionCheck.RectValueOriginal

open MeasureTheory Paper01.Adaptive Paper01.Upper.IntervalSolver
open RectValueCertificate (board base value)
open RectValueCounting (residue)
noncomputable section

abbrev Row (a K : ℕ) := Fin a ⊕ Fin (K+1)
abbrev Col (b K : ℕ) := Fin b ⊕ (Unit ⊕ Fin (K+1))

/-- Ordinary column j has an auxiliary initial section of size 1+(j mod K). -/
def support {b K : ℕ} (hK : 0 < K) (j : Fin b) : Finset (Fin (K+1)) :=
  Finset.Iio (residue hK j).succ

theorem size_support {b K : ℕ} (hK : 0 < K) (j : Fin b) :
    (support hK j).card = (residue hK j).val + 1 := Fin.card_Iio _

theorem spare {b K : ℕ} (hK : 0 < K) (j : Fin b) :
    Fin.last K ∉ support hK j := by
  rw [support, Finset.mem_Iio]
  exact not_lt_of_ge (Fin.le_last _)

theorem actual_value {a b K : ℕ} (hK : 0 < K) (i : Fin a) (j : Fin b) :
    gameValue (fun r c => (board (support hK) i j r c : ℝ)) =
      value ((residue hK j).val + 1) := by
  obtain ⟨x, y, lo, hi⟩ := RectValueCertificate.certified_value
    (support hK) i j (Fin.last K) (spare hK j)
  rw [← size_support hK j]
  exact le_antisymm (bounds_value (x := x) (y := y) lo hi).2
    (bounds_value (x := x) (y := y) lo hi).1

private theorem ordered_gap {k l K : ℕ} (hkl : k < l) (hl : l ≤ K) :
    1 / (2 * (K : ℝ) + 1)^2 ≤ value l - value k := by
  have denom : (2*(k:ℝ)+1) * (2*(l:ℝ)+1) ≤ (2*(K:ℝ)+1)^2 := by
    rw [pow_two]
    have hk' : (k:ℝ) ≤ K := by exact_mod_cast hkl.le.trans hl
    have hl' : (l:ℝ) ≤ K := by exact_mod_cast hl
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have num : (1:ℝ) ≤ (l:ℝ) - k := by
    have h : (k:ℝ) + 1 ≤ l := by exact_mod_cast hkl
    linarith
  calc
    _ ≤ 1 / ((2*(k:ℝ)+1) * (2*(l:ℝ)+1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) denom
    _ ≤ ((l:ℝ)-k) / ((2*(k:ℝ)+1)*(2*(l:ℝ)+1)) :=
      div_le_div_of_nonneg_right num (by positivity)
    _ = _ := by unfold value; field_simp; ring

theorem separated {K : ℕ} (s : ℝ) (hs : s * (2*(K:ℝ)+1)^2 < 1)
    (u : ℝ) (k l : Fin K)
    (hk : |u - value (k.val + 1)| ≤ s/2)
    (hl : |u - value (l.val + 1)| ≤ s/2) : k = l := by
  have hs' : s < 1/(2*(K:ℝ)+1)^2 := (lt_div_iff₀ (by positivity)).2 hs
  rcases lt_trichotomy k.val l.val with h | h | h
  · have gap := ordered_gap (k := k.val+1) (l := l.val+1) (K := K) (by omega) l.isLt
    linarith [(abs_le.mp hk).2, (abs_le.mp hl).1]
  · exact Fin.ext h
  · have gap := ordered_gap (k := l.val+1) (l := k.val+1) (K := K) (by omega) k.isLt
    linarith [(abs_le.mp hl).2, (abs_le.mp hk).1]

private def marked {a b K : ℕ} : Fin a × Fin b ↪ Row a K × Col b K :=
  ⟨fun z => (.inl z.1, .inl z.2), by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simpa using h⟩

/-- Physical row and column counts, including every auxiliary action. -/
theorem dimensions (a b K : ℕ) :
    Fintype.card (Row a K) = a + K + 1 ∧
    Fintype.card (Col b K) = b + K + 2 := by
  simp [Row, Col, Fintype.card_sum]
  omega

def estimateEvent {Ω R C : Type*} [Fintype R] [Fintype C]
    (ask : Ω → Rule (R × C) ℚ)
    (out : Ω → Transcript (R × C) ℚ → ℝ)
    (rounds : ℕ) (s : ℝ) (A : R → C → ℚ) : Set Ω :=
  {w | |out w (run (ask w) (fun _ z => A z.1 z.2) rounds) -
    gameValue (fun r c => (A r c : ℝ))| ≤ s/2}

/-- For all private random tapes, every input-wise successful estimator on
binary rational matrices with the indicated row and column counts must pay
the displayed finite-dimensional lower bound. Repeated addresses are free. -/
theorem reindexed_lower {Ω R C : Type*} [MeasurableSpace Ω]
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b K : ℕ) (hK : 0 < K)
    (er : Row a K ≃ R) (ec : Col b K ≃ C)
    (s p Q : ℝ) (hs : s * (2*(K:ℝ)+1)^2 < 1)
    (ask : Ω → Rule (R × C) ℚ)
    (out : Ω → Transcript (R × C) ℚ → ℝ) (rounds : ℕ) (hr : rounds ≤ 1)
    (perf : ∀ A : R → C → ℚ, (∀ r c, A r c = 0 ∨ A r c = 1) →
      MeasurableSet (estimateEvent ask out rounds s A) ∧
      p ≤ μ.real (estimateEvent ask out rounds s A))
    (hi : Integrable (fun w => ((RectValueCounting.addresses (ask w) rounds).toFinset.card : ℝ)) μ)
    (hq : ∫ w, ((RectValueCounting.addresses (ask w) rounds).toFinset.card : ℝ) ∂μ ≤ Q) :
    p * a * b ≤ (a:ℝ) * (b ⌈/⌉ K) + Q := by
  let A (z : Fin a × Fin b) (r : R) (c : C) :=
    board (support hK) z.1 z.2 (er.symm r) (ec.symm c)
  let v (k : Fin K) := value (k.val + 1)
  let addr := (marked (a := a) (b := b) (K := K)).trans (er.prodCongr ec).toEmbedding
  have val (z : Fin a × Fin b) : gameValue (fun r c => (A z r c : ℝ)) = v (residue hK z.2) := by
    obtain ⟨x, y, lo, hi⟩ := RectValueCertificate.reindex_value er ec
      (RectValueCertificate.certified_value (support hK) z.1 z.2 (Fin.last K) (spare hK z.2))
    rw [show v (residue hK z.2) = value (support hK z.2).card from
      congrArg value (size_support hK z.2).symm]
    exact le_antisymm (bounds_value (x := x) (y := y) lo hi).2
      (bounds_value (x := x) (y := y) lo hi).1
  have agree (z : Fin a × Fin b) (q : R × C) (hn : q ≠ addr z) :
      A z q.1 q.2 = base (support hK) z.1 (er.symm q.1) (ec.symm q.2) := by
    apply RectValueCertificate.agree
    intro eq
    apply hn
    exact Prod.ext (er.symm_apply_eq.mp (congrArg Prod.fst eq))
      (ec.symm_apply_eq.mp (congrArg Prod.snd eq))
  have eqEvent (z : Fin a × Fin b) :
      RectValueCounting.accurate ask out rounds (fun z => Function.uncurry (A z))
        (residue hK) v (s/2) z = estimateEvent ask out rounds s (A z) := by
    ext w
    simp only [RectValueCounting.accurate, estimateEvent, Set.mem_ofPred_eq]
    rw [val z]
    rfl
  have pf (z : Fin a × Fin b) := perf (A z) (fun r c =>
    RectValueCertificate.binary (support hK) z.1 z.2 (er.symm r) (ec.symm c))
  have result := RectValueCounting.randomized_lower μ p Q ask out rounds hr
    addr (fun z => Function.uncurry (A z))
    (fun i q => base (support hK) i (er.symm q.1) (ec.symm q.2)) agree
    (residue hK) (b ⌈/⌉ K) (RectValueCounting.balanced hK) v (s/2) (separated s hs)
    (fun z => by rw [eqEvent]; exact (pf z).1) (fun z => by rw [eqEvent]; exact (pf z).2) hi hq
  simpa using result

/-- The same theorem for the standard physical address space Fin N × Fin M,
where N=a+K+1 and M=b+K+2. -/
theorem one_batch_value_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b K : ℕ) (hK : 0 < K)
    (s p Q : ℝ) (hs : s * (2*(K:ℝ)+1)^2 < 1)
    (ask : Ω → Rule (Fin (a+K+1) × Fin (b+K+2)) ℚ)
    (out : Ω → Transcript (Fin (a+K+1) × Fin (b+K+2)) ℚ → ℝ) (rounds : ℕ) (hr : rounds ≤ 1)
    (perf : ∀ A : Fin (a+K+1) → Fin (b+K+2) → ℚ, (∀ r c, A r c = 0 ∨ A r c = 1) →
      MeasurableSet (estimateEvent ask out rounds s A) ∧
      p ≤ μ.real (estimateEvent ask out rounds s A))
    (hi : Integrable (fun w => ((RectValueCounting.addresses (ask w) rounds).toFinset.card : ℝ)) μ)
    (hq : ∫ w, ((RectValueCounting.addresses (ask w) rounds).toFinset.card : ℝ) ∂μ ≤ Q) :
    p * a * b ≤ (a:ℝ) * (b ⌈/⌉ K) + Q :=
  reindexed_lower μ a b K hK (Fintype.equivFinOfCardEq (dimensions a b K).1)
    (Fintype.equivFinOfCardEq (dimensions a b K).2) s p Q hs ask out rounds hr perf hi hq

#print axioms one_batch_value_lower

end
end Paper01.ExtensionCheck.RectValueOriginal
