import AdaptiveTranscript
import Endpoint14.FreshGuess
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Truncating the adaptive estimator before a whole unaffordable batch.
The loss is charged to the original run, even on paths where truncation
changes all later addresses. The two runs share a private tape. -/
namespace Endpoint14.Coupling

open Paper01.Adaptive
open scoped Classical

variable {Cell Answer W : Type*}

def truncate (e : Experiment Cell Answer W) (cap : ℕ) :
    Experiment Cell Answer W :=
  { e with ask := fun w => capped (e.ask w) cap }

def cost (e : Experiment Cell Answer W) (b : Bool) (w : W) : ℕ :=
  queryCount (run (e.ask w) (fun _ => e.oracle b w) e.rounds)

theorem hard_budget (e : Experiment Cell Answer W) (cap : ℕ) (w : W) :
    queryCount (run ((truncate e cap).ask w) (e.sim w) e.rounds) ≤ cap ∧
    ∀ b, cost (truncate e cap) b w ≤ cap :=
  ⟨capped_budget _ _ _ _, fun _ => capped_budget _ _ _ _⟩

theorem estimate_preserved (e : Experiment Cell Answer W) (cap : ℕ) (b : Bool)
    (w : W) (h : cost e b w ≤ cap) :
    (truncate e cap).estimate b w = e.estimate b w :=
  congrArg (e.output w) (capped_run_eq_when_affordable _ _ _ _ h)

def queried (e : Experiment Cell Answer W) (w : W) (t : ℕ) (q : Cell) : Prop :=
  q ∈ e.ask w t (run (e.ask w) (e.sim w) t)

def discrepancy (e : Experiment Cell Answer W) (w : W) (t : ℕ) (q : Cell) : Prop :=
  e.sim w t q ≠ e.oracle false w q ∨ e.sim w t q ≠ e.oracle true w q

/-- Repeat reads retain the answer obtained on their first query. -/
def caches (e : Experiment Cell Answer W) : Prop :=
  ∀ w i j q, i < j → queried e w i q → queried e w j q → e.sim w i q = e.sim w j q

def freshHit (e : Experiment Cell Answer W) (w : W) (t : ℕ) : Prop :=
  ∃ q, queried e w t q ∧ discrepancy e w t q ∧ ∀ j < t, ¬ queried e w j q

/-- The first disagreeing round contains a first query with a disagreement.
The argument is on the simulated trajectory and includes repeated addresses. -/
theorem bad_iff_first_query (e : Experiment Cell Answer W) (cache : caches e) (w : W) :
    e.bad w ↔ ∃ t < e.rounds, freshHit e w t := by
  classical
  constructor
  · intro h
    let P := fun t => t < e.rounds ∧ ∃ q, queried e w t q ∧ discrepancy e w t q
    have ex : ∃ t, P t := h
    obtain ⟨ht,q,hq,hd⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,ht,q,hq,hd,?_⟩
    intro j hj hjq
    have eq := cache w j (Nat.find ex) q hj hjq hq
    have prev : discrepancy e w j q := by
      unfold discrepancy at hd ⊢
      rw [eq]
      exact hd
    exact Nat.find_min ex hj ⟨lt_trans hj ht,q,hjq,prev⟩
  · rintro ⟨t,ht,q,hq,hd,_⟩
    exact ⟨t,ht,q,hq,hd⟩

/-- Sum the conditional per-round fresh-query bounds without paying for
unused slots in an adaptive budget. The per-round hypothesis is a count on
the unconditioned sample of worlds; the upper side is the sum of actual
batch sizes over that same sample. -/
theorem bad_count_of_round_charges (e : Experiment Cell Answer W)
    (worlds : Finset W) (factor cap : ℕ) (cache : caches e)
    (localBound : ∀ t < e.rounds,
      factor * (∑ w ∈ worlds, if freshHit e w t then 1 else 0) ≤
        ∑ w ∈ worlds, (e.ask w t (run (e.ask w) (e.sim w) t)).length)
    (hard : ∀ w ∈ worlds, queryCount (run (e.ask w) (e.sim w) e.rounds) ≤ cap) :
    factor * (∑ w ∈ worlds, if e.bad w then 1 else 0) ≤ worlds.card * cap := by
  classical
  let rounds := Finset.range e.rounds
  let hit := fun (t : ℕ) (w : W) => if freshHit e w t then 1 else (0:ℕ)
  have cover (w : W) : (if e.bad w then 1 else 0) ≤ ∑ t ∈ rounds, hit t w := by
    by_cases h : e.bad w
    · rw [if_pos h]
      obtain ⟨t,ht,hf⟩ := (bad_iff_first_query e cache w).1 h
      have hu := Finset.single_le_sum (f := fun t => hit t w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      simpa [hit,hf,rounds] using hu
    · simp [h]
  calc
    _ ≤ factor * (∑ w ∈ worlds, ∑ t ∈ rounds, hit t w) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun w _ => cover w)
    _ = ∑ t ∈ rounds, factor * ∑ w ∈ worlds, hit t w := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ t ∈ rounds, ∑ w ∈ worlds, (e.ask w t (run (e.ask w) (e.sim w) t)).length :=
      Finset.sum_le_sum fun t ht => localBound t (Finset.mem_range.mp ht)
    _ = ∑ w ∈ worlds, queryCount (run (e.ask w) (e.sim w) e.rounds) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => sum_range_batch_lengths _ _ _
    _ ≤ ∑ _ ∈ worlds, cap := Finset.sum_le_sum hard
    _ = _ := by simp

/-- Condition on a prefix that fixes the current batch. Different query
slots may test different independent row and letter coordinates. For each
slot the change of coordinates identifies its own pair with R × M and
collects all other randomness in Z. -/
theorem cylinder_batch {X R M Z : Type} [Fintype X] [Fintype R] [Fintype M]
    [Fintype Z] (slots : ℕ) (coords : Fin slots → X ≃ R × M × Z)
    (row : Fin slots → R) (letter : Fin slots → M)
    (event : Fin slots → X → Prop) (total : X ≃ R × M × Z)
    (necessary : ∀ k u, event k u →
      (coords k u).1 = row k ∧ (coords k u).2.1 = letter k) :
    (Fintype.card R * Fintype.card M) *
      (∑ u : X, if ∃ k, event k u then 1 else 0) ≤ slots * Fintype.card X := by
  classical
  have num : (∑ u : X, if ∃ k, event k u then 1 else 0) ≤ slots * Fintype.card Z := by
    have hb := FreshGuess.varying_coordinates (fun k => (coords k).symm) row letter event
      (fun k r m z h => by simpa using necessary k _ h)
    simp only [Fintype.card_fin] at hb
    apply le_trans _ hb
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∃ k, event k u <;> simp [h]
  have card := Fintype.card_congr total
  simp only [Fintype.card_prod] at card
  rw [card]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ num
    _ = _ := by ring

noncomputable def flag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem paired_success (e : Experiment Cell Answer W) (w : W)
    (v₀ v₁ s : ℝ) (gap : 2*s < v₁-v₀) :
    flag (|e.estimate false w-v₀| ≤ s) + flag (|e.estimate true w-v₁| ≤ s) ≤
      1 + flag (e.bad w) := by
  classical
  by_cases hb : e.bad w
  · simp only [flag, if_pos hb]
    split_ifs <;> norm_num
  · have he := e.estimate_eq_of_not_bad w hb
    have hn : ¬ (|e.estimate false w-v₀| ≤ s ∧ |e.estimate true w-v₁| ≤ s) := by
      rintro ⟨h₀,h₁⟩
      rw [← he] at h₁
      exact not_correct_for_both gap h₀ h₁
    simp only [flag, if_neg hb]
    split_ifs <;> norm_num
    exact hn ⟨by assumption, by assumption⟩

/-- Pointwise Markov charge. On a discarded path a lost unit of success
is paid for by cost/cap. There is no condition on answers after the abort. -/
theorem loss_le_cost (e : Experiment Cell Answer W) (cap : ℕ) (hc : 0 < cap)
    (b : Bool) (w : W) (v s : ℝ) :
    flag (|e.estimate b w-v| ≤ s) ≤
      flag (|(truncate e cap).estimate b w-v| ≤ s) +
        (cost e b w : ℝ) / (cap : ℝ) := by
  classical
  by_cases ha : cost e b w ≤ cap
  · rw [estimate_preserved _ _ _ _ ha]
    exact le_add_of_nonneg_right (by positivity)
  · have h₁ : (1 : ℝ) ≤ (cost e b w : ℝ) / (cap : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hc : (0:ℝ) < cap)).2
      rw [one_mul]
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ha))
    simp only [flag]
    split_ifs <;> linarith

/-- Both real runs are compared with the same capped simulator, while the
two costs in the error term are those of the original algorithm. -/
theorem paired_expected_budget_bound (e : Experiment Cell Answer W)
    (cap : ℕ) (hc : 0 < cap) (w : W) (v₀ v₁ s : ℝ) (gap : 2*s < v₁-v₀) :
    flag (|e.estimate false w-v₀| ≤ s) + flag (|e.estimate true w-v₁| ≤ s) ≤
      1 + flag ((truncate e cap).bad w) +
        (cost e false w : ℝ)/(cap : ℝ) + (cost e true w : ℝ)/(cap : ℝ) := by
  linarith [paired_success (truncate e cap) w v₀ v₁ s gap,
    loss_le_cost e cap hc false w v₀ s, loss_le_cost e cap hc true w v₁ s]

open MeasureTheory

/-- The retained success event is measurable and certifies the *actual*
capped estimator. Private randomness ranges over any probability space,
including a continuous random tape. -/
theorem retain_seven_twelfths [MeasurableSpace W] (μ : Measure W)
    [IsProbabilityMeasure μ] (e : Experiment Cell Answer W)
    (b : Bool) (v s : ℝ) (cap : ℕ) (hc : 0 < cap)
    (S : Set W) (hm : MeasurableSet S) (win : (2:ℝ)/3 ≤ μ.real S)
    (correct : ∀ w ∈ S, |e.estimate b w-v| ≤ s)
    (hmCost : MeasurableSet {w | cost e b w ≤ cap})
    (hiCost : Integrable (fun w => (cost e b w : ℝ)) μ)
    (budget : (∫ w, (cost e b w : ℝ) ∂μ) ≤ (cap:ℝ)/12) :
    ∃ K : Set W, MeasurableSet K ∧ (7:ℝ)/12 ≤ μ.real K ∧
      ∀ w ∈ K, |(truncate e cap).estimate b w-v| ≤ s := by
  classical
  let K := S ∩ {w | cost e b w ≤ cap}
  have hK : MeasurableSet K := hm.inter hmCost
  have hcap : (0:ℝ) < cap := by exact_mod_cast hc
  have hkInt : Integrable (K.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator hK
  have costInt := hiCost.div_const (cap:ℝ)
  have point (w : W) : S.indicator (fun _ => (1:ℝ)) w ≤
      K.indicator (fun _ => (1:ℝ)) w + (cost e b w : ℝ)/(cap:ℝ) := by
    by_cases hs : w ∈ S
    · by_cases ha : cost e b w ≤ cap
      · have hw : w ∈ K := ⟨hs,ha⟩
        simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hw]
        exact le_add_of_nonneg_right (by positivity)
      · have hw : w ∉ K := fun h => ha h.2
        simp only [Set.indicator_of_mem hs, Set.indicator_of_notMem hw, zero_add]
        apply (le_div_iff₀ hcap).2
        rw [one_mul]
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ha))
    · have hw : w ∉ K := fun h => hs h.1
      simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem hw, zero_add]
      positivity
  have integ := integral_mono ((integrable_const (1:ℝ)).indicator hm) (hkInt.add costInt) point
  change (∫ w, S.indicator (fun _ => (1:ℝ)) w ∂μ) ≤
    ∫ w, K.indicator (fun _ => (1:ℝ)) w + (cost e b w : ℝ)/(cap:ℝ) ∂μ at integ
  have intS : (∫ w, S.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real S :=
    integral_indicator_one hm
  have intK : (∫ w, K.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real K :=
    integral_indicator_one hK
  rw [intS, integral_add hkInt costInt, intK, integral_div] at integ
  have small : (∫ w, (cost e b w : ℝ) ∂μ)/(cap:ℝ) ≤ 1/12 := by
    apply (div_le_iff₀ hcap).2
    linarith
  refine ⟨K, hK, by linarith, ?_⟩
  intro w hw
  rw [estimate_preserved e cap b w hw.2]
  exact correct w hw.1

/-- Average the paired-transcript inequality over arbitrary private tapes.
Only real success events must be measurable. A uniform bound on the number
of conflicting worlds for each tape suffices, even if the simulator's
conflict event is not supplied as a measurable event in the tape. -/
theorem average_over_tapes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype W] [Nonempty W]
    (e : Ω → Experiment Cell Answer W) (v : Bool → ℝ) (s : ℝ)
    (gap : 2*s < v true-v false) (p δ : ℝ) (S : Bool → W → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w)) (win : ∀ b w, p ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w → |(e ω).estimate b w-v b| ≤ s)
    (conflicts : ∀ ω, (∑ w : W, flag ((e ω).bad w)) ≤ (Fintype.card W:ℝ)*δ) :
    2*p ≤ 1+δ := by
  classical
  let f (b : Bool) (w : W) := (S b w).indicator (fun _ => (1:ℝ))
  have hi (b : Bool) (w : W) : Integrable (f b w) μ :=
    (integrable_const _).indicator (meas b w)
  have he (b : Bool) (w : W) : (∫ ω, f b w ω ∂μ) = μ.real (S b w) :=
    integral_indicator_one (meas b w)
  have hf (b : Bool) (w : W) (ω : Ω) :
      f b w ω ≤ flag (|(e ω).estimate b w-v b| ≤ s) := by
    by_cases h : ω ∈ S b w
    · simp [f, h, flag, correct b w ω h]
    · simp only [f, Set.indicator_of_notMem h, flag]
      split_ifs <;> norm_num
  have point (ω : Ω) : (∑ w : W, (f false w ω + f true w ω)) ≤
      (Fintype.card W:ℝ) * (1+δ) := by
    calc
      _ ≤ ∑ w : W, (1 + flag ((e ω).bad w)) := by
        apply Finset.sum_le_sum
        intro w _
        exact (add_le_add (hf false w ω) (hf true w ω)).trans
          (paired_success (e ω) w (v false) (v true) s gap)
      _ = (Fintype.card W:ℝ) + ∑ w : W, flag ((e ω).bad w) := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := by linarith [conflicts ω]
  have many : (Fintype.card W:ℝ)*(2*p) ≤
      ∫ ω, ∑ w : W, (f false w ω + f true w ω) ∂μ := by
    rw [integral_finsetSum Finset.univ (f := fun w ω => f false w ω + f true w ω)
      (fun w _ => (hi false w).add (hi true w))]
    calc
      _ = ∑ _ : W, (2*p) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w _
        rw [integral_add (hi false w) (hi true w), he false w, he true w]
        linarith [win false w, win true w]
  have upper := integral_mono
    (integrable_finsetSum Finset.univ (fun w _ => (hi false w).add (hi true w)))
    (integrable_const ((Fintype.card W:ℝ) * (1+δ))) point
  change (∫ ω, ∑ w : W, (f false w ω + f true w ω) ∂μ) ≤
    ∫ _ : Ω, (Fintype.card W:ℝ)*(1+δ) ∂μ at upper
  have cardPos : (0:ℝ) < Fintype.card W := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
  apply (le_of_mul_le_mul_left · cardPos)
  simpa using many.trans upper

end Endpoint14.Coupling
