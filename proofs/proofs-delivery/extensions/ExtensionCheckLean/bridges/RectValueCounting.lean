import DegreeOneCounting
import Mathlib.Algebra.Order.Floor.Div
import RectOneBatchOriginal

/-! Appendix K.3. At a fixed tape the list of queries is chosen before any
answers are read. For a fixed hidden row, all missed marked cells give one
common transcript. A common estimate can fit at most one value class. -/

namespace Paper01.ExtensionCheck.RectValueCounting

open Paper01.Adaptive
open Paper01.Upper.DegreeOneCounting (ind)
open MeasureTheory
open scoped Classical

/-- Residues give an explicit almost equal partition of the ordinary columns. -/
def residue {b K : ℕ} (hK : 0 < K) (j : Fin b) : Fin K :=
  ⟨j.val % K, Nat.mod_lt _ hK⟩

theorem balanced {b K : ℕ} (hK : 0 < K) (k : Fin K) :
    (Finset.univ.filter (fun j : Fin b => residue hK j = k)).card ≤ b ⌈/⌉ K := by
  classical
  rw [← Finset.card_range (b ⌈/⌉ K)]
  apply Finset.card_le_card_of_injOn (fun j : Fin b => j.val / K)
  · intro j _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hK).mpr
    have h : b ≤ K * (b ⌈/⌉ K) := (ceilDiv_le_iff_le_mul hK).mp le_rfl
    simpa [Nat.mul_comm] using j.isLt.trans_le h
  · intro i hi j hj hq
    have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have hr : i.val % K = j.val % K := congrArg Fin.val he
    change i.val / K = j.val / K at hq
    apply Fin.ext
    calc
      i.val = i.val % K + K * (i.val / K) := (Nat.mod_add_div _ _).symm
      _ = j.val % K + K * (j.val / K) := by rw [hr,hq]
      _ = j.val := Nat.mod_add_div _ _

def addresses {C V : Type*} (ask : Rule C V) (rounds : ℕ) : List C :=
  if rounds = 0 then [] else ask 0 []

/-- The two full batch records coincide whenever the exceptional cell is absent. -/
theorem missed_transcript {C V : Type*} (ask : Rule C V) {rounds : ℕ} (hr : rounds ≤ 1)
    (A D : C → V) (mark : C) (agree : ∀ q, q ≠ mark → A q = D q)
    (hmiss : mark ∉ addresses ask rounds) :
    run ask (fun _ => A) rounds = run ask (fun _ => D) rounds := by
  apply run_eq_on_simulated_queries
  intro t ht q hq
  have ht' : t = 0 := by omega
  have hr' : rounds = 1 := by omega
  subst t rounds
  apply agree q
  rintro rfl
  exact hmiss (by simpa [addresses,run] using hq)

variable {I J C V K : Type*} [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq C]

private theorem sum_ind {T : Type*} [Fintype T] (P : T → Prop) :
    ∑ t, ind (P t) = ((Finset.univ.filter P).card : ℝ) := by
  classical
  simpa only [ind] using Finset.sum_boole (R := ℝ) P Finset.univ

/-- A fixed tape pays only once per distinct queried address in this inequality.
Additional cells outside the candidate rectangle can only increase the right side. -/
theorem fixed_tape (addr : I × J ↪ C) (qs : List C) (klass : J → K)
    (d : ℕ) (hsize : ∀ k, (Finset.univ.filter (fun j => klass j = k)).card ≤ d)
    (v : K → ℝ) (e : ℝ) (sep : ∀ u k l, |u - v k| ≤ e → |u - v l| ≤ e → k = l)
    (out : I × J → ℝ) (base : I → ℝ)
    (miss : ∀ z, addr z ∉ qs → out z = base z.1) :
    ∑ z : I × J, ind (|out z - v (klass z.2)| ≤ e) ≤
      (Fintype.card I : ℝ) * d + qs.toFinset.card := by
  classical
  let G (i : I) (j : J) := |base i - v (klass j)| ≤ e
  have row (i : I) : ∑ j, ind (G i j) ≤ (d : ℝ) := by
    rw [sum_ind]
    apply Nat.cast_le.mpr
    by_cases h : ∃ j, G i j
    · obtain ⟨j,hj⟩ := h
      refine (Finset.card_le_card ?_).trans (hsize (klass j))
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sep _ _ _ (Finset.mem_filter.mp hl).2 hj⟩
    · have hempty : Finset.univ.filter (G i) = ∅ := by
        ext j
        simp [show ¬ G i j from fun hj => h ⟨j,hj⟩]
      simp [hempty]
  have total : ∑ z : I × J, ind (G z.1 z.2) ≤ (Fintype.card I : ℝ) * d := by
    rw [Fintype.sum_prod_type]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => row i
  have hits : ∑ z : I × J, ind (addr z ∈ qs) ≤ (qs.toFinset.card : ℝ) := by
    rw [sum_ind]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn addr
    · intro z hz
      apply List.mem_toFinset.mpr
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hz
    · exact addr.injective.injOn
  calc
    _ ≤ ∑ z : I × J, (ind (G z.1 z.2) + ind (addr z ∈ qs)) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hh : addr z ∈ qs
      · rw [show ind (addr z ∈ qs) = 1 by simp [ind,hh]]
        linarith [Upper.DegreeOneCounting.ind_le_one (|out z - v (klass z.2)| ≤ e),
          Upper.DegreeOneCounting.ind_nonneg (G z.1 z.2)]
      · simp [ind,hh,miss z hh,G]
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add total hits

def accurate {Ω : Type*} (ask : Ω → Rule C V) (out : Ω → Transcript C V → ℝ)
    (rounds : ℕ) (A : I × J → C → V) (klass : J → K) (v : K → ℝ)
    (e : ℝ) (z : I × J) : Set Ω :=
  {w | |out w (run (ask w) (fun _ => A z) rounds) - v (klass z.2)| ≤ e}

/-- The one-batch lower bound for every probability space of private tapes
and every decoder. The cost in the hypothesis counts distinct physical cells. -/
theorem randomized_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p Q : ℝ)
    (ask : Ω → Rule C V) (out : Ω → Transcript C V → ℝ) (rounds : ℕ) (hr : rounds ≤ 1)
    (addr : I × J ↪ C) (A : I × J → C → V) (base : I → C → V)
    (agree : ∀ z q, q ≠ addr z → A z q = base z.1 q)
    (klass : J → K) (d : ℕ)
    (hsize : ∀ k, (Finset.univ.filter (fun j => klass j = k)).card ≤ d)
    (v : K → ℝ) (e : ℝ) (sep : ∀ u k l, |u - v k| ≤ e → |u - v l| ≤ e → k = l)
    (hm : ∀ z, MeasurableSet (accurate ask out rounds A klass v e z))
    (win : ∀ z, p ≤ μ.real (accurate ask out rounds A klass v e z))
    (hi : Integrable (fun w => ((addresses (ask w) rounds).toFinset.card : ℝ)) μ)
    (hq : ∫ w, ((addresses (ask w) rounds).toFinset.card : ℝ) ∂μ ≤ Q) :
    p * (Fintype.card I : ℝ) * Fintype.card J ≤ (Fintype.card I : ℝ) * d + Q := by
  have h := RectOneBatchOriginal.average μ p (accurate ask out rounds A klass v e) hm win
    _ hi hq (base := (Fintype.card I : ℝ) * d) (by
      intro w
      apply fixed_tape addr (addresses (ask w) rounds) klass d hsize v e sep
        (fun z => out w (run (ask w) (fun _ => A z) rounds))
        (fun i => out w (run (ask w) (fun _ => base i) rounds))
      intro z hmiss
      exact congrArg (out w) (missed_transcript (ask w) hr (A z) (base z.1) (addr z)
        (agree z) hmiss))
  simpa [Fintype.card_prod, mul_assoc] using h

#print axioms balanced
#print axioms randomized_lower
end Paper01.ExtensionCheck.RectValueCounting
