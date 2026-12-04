import SamplingHit
import SamplingNet
import DenseSampling

/-! Section 2, Lemma 2. The row group is the index type I (use the subtype of
an arbitrary nonempty group of rows). Draws are independent and uniform with
replacement. The failure event quantifies over all probability vectors, so
the guarantee remains valid after adaptively selecting a candidate. -/

namespace Paper01.RowSampling
open Finset SamplingHit SamplingNet DenseSampling
open scoped BigOperators

noncomputable def uniformWeight (I : Type*) [Fintype I] (_ : I) : ℝ :=
  1 / (Fintype.card I : ℝ)

theorem uniform_mass {I : Type*} [Fintype I] (S : Finset I) :
    ∑ i ∈ S, uniformWeight I i = S.card / (Fintype.card I : ℝ) := by
  simp [uniformWeight, div_eq_mul_inv]

theorem uniform_total {I : Type*} [Fintype I] [Nonempty I] :
    ∑ i, uniformWeight I i = 1 := by
  rw [uniform_mass]; simp [Fintype.card_ne_zero]

/-- Probability that the sample admits some violating column strategy. -/
noncomputable def badRows {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : I → J → ℝ) (v δ η : ℝ) (N : ℕ) : Finset (Fin N → I) := by
  classical
  exact univ.filter (fun ω => ∃ y : J → ℝ,
    (∀ j, 0 ≤ y j) ∧ (∑ j, y j = 1) ∧
    (∀ a, ∑ j, y j * A (ω a) j ≤ v + δ) ∧
    η * Fintype.card I < ((univ.filter (fun i => v + 3*δ < ∑ j, y j * A i j)).card : ℝ))

/-- If the sampling budget is rounded up as in the paper, the total
probability of all transcripts allowing a violating post-selected strategy
is at most ξ. Both the empirical approximation and the finite hitting
probability are instantiated here. -/
theorem row_sampling_lemma {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [DecidableEq I] (A : I → J → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v δ η ξ : ℝ) (hd : 0 < δ) (hξ : 0 < ξ) {k N : ℕ} (hk : 0 < k)
    (netBudget : Real.log (4 * (Fintype.card I:ℝ)) ≤ 2*k*(δ/2)^2)
    (rowBudget : (k:ℝ)*Real.log (Fintype.card J:ℝ) - Real.log ξ ≤ (N:ℝ)*η) :
    ∑ w ∈ badRows A v δ η N, drawWeight (uniformWeight I) w ≤ ξ := by
  classical
  let Emp := Fin k → J
  let tval (t : Emp) (i : I) : ℝ := (∑ a, A i (t a))/(k:ℝ)
  let test (t : Emp) := univ.filter (fun i => v + 2*δ < tval t i)
  let F := univ.filter (fun t : Emp => η * Fintype.card I < ((test t).card : ℝ))
  have cardI : (0:ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  have cardJ : (0:ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have nonneg (i : I) : 0 ≤ uniformWeight I i := by unfold uniformWeight; positivity
  have heavy (t : Emp) (ht : t ∈ F) : η ≤ ∑ i ∈ test t, uniformWeight I i := by
    rw [uniform_mass, le_div_iff₀ cardI]
    exact (mem_filter.mp ht).2.le
  have incl : badRows A v δ η N ⊆ F.biUnion (fun t => miss N (test t)) := by
    intro w hw
    obtain ⟨y, hy, ht, feas, bad⟩ := (mem_filter.mp (show w ∈ badRows A v δ η N from hw)).2
    have hnet := finite_weight_net y hy ht A 0 1 (δ/2) zero_lt_one (by positivity)
      (by simpa using unit) hk (by simpa using netBudget)
    obtain ⟨t, htval⟩ := hnet
    by_contra outside
    have hit (t : Emp) (hb : η * ((univ : Finset I).card : ℝ) <
        ((univ.filter (fun i => v + 2*δ < tval t i)).card : ℝ)) :
        ∃ a, v + 2*δ < tval t (w a) := by
      by_contra! hx
      have hf : t ∈ F := mem_filter.mpr ⟨mem_univ _, by simpa [test] using hb⟩
      apply outside
      apply mem_biUnion.mpr
      refine ⟨t, hf, mem_miss.mpr (fun i hi => ?_)⟩
      exact (not_lt_of_ge (hx i)) (mem_filter.mp hi).2
    have transfer := row_hitting_transfer (univ : Finset I) w tval v δ η hd.le hit
      (fun i => ∑ j, y j * A i j)
      ⟨t, fun i => by simpa [tval, abs_sub_comm] using (htval i).le⟩ feas
    exact (not_lt_of_ge (by simpa using transfer)) bad
  have unionBound := any_miss_le F test N (uniformWeight I) uniform_total nonneg η heavy
  have hcount : (F.card : ℝ) ≤ (Fintype.card J:ℝ)^k := by
    have := card_le_card (filter_subset (fun t : Emp => η * Fintype.card I < ((test t).card:ℝ)) univ)
    simpa [F, Emp] using (show (F.card : ℝ) ≤ (Fintype.card Emp : ℝ) by exact_mod_cast this)
  have rate : (Fintype.card J:ℝ)^k * Real.exp (-(N:ℝ)*η) ≤ ξ := by
    rw [← Real.exp_log cardJ, ← Real.exp_nat_mul, ← Real.exp_add]
    convert (Real.exp_le_exp.mpr (by linarith : (k:ℝ)*Real.log (Fintype.card J:ℝ) +
            -(N:ℝ)*η ≤ Real.log ξ)).trans_eq (Real.exp_log hξ) using 1
  calc
    _ ≤ ∑ w ∈ F.biUnion (fun t => miss N (test t)), drawWeight (uniformWeight I) w :=
      sum_le_sum_of_subset_of_nonneg incl (fun w _ _ => Finset.prod_nonneg (fun i _ => nonneg (w i)))
    _ ≤ _ := unionBound
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans rate

/-- The explicit two ceilings of the manuscript. For a row group of size m,
the empirical-net budget uses log(4m), which is at most log(4n) in the square
input of the paper. -/
theorem row_sampling_ceiling {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [DecidableEq I]
    (A : I → J → ℝ) (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (v δ η ξ : ℝ) (hd : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) :
    let k := ⌈2 * Real.log (4 * (Fintype.card I:ℝ)) / δ^2⌉₊
    let N := ⌈((k:ℝ)*Real.log (Fintype.card J:ℝ) - Real.log ξ)/η⌉₊
    ∑ w ∈ badRows A v δ η N, drawWeight (uniformWeight I) w ≤ ξ := by
  classical
  let k := ⌈2 * Real.log (4 * (Fintype.card I:ℝ)) / δ^2⌉₊
  let N := ⌈((k:ℝ)*Real.log (Fintype.card J:ℝ) - Real.log ξ)/η⌉₊
  change ∑ w ∈ badRows A v δ η N, drawWeight (uniformWeight I) w ≤ ξ
  have hc : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hl : 0 < Real.log (4 * (Fintype.card I:ℝ)) := Real.log_pos (by linarith)
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  apply row_sampling_lemma A unit v δ η ξ hd hξ hk
  · have hc' : 2 * Real.log (4*(Fintype.card I:ℝ)) / δ^2 ≤ (k:ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ (sq_pos_of_pos hd)).mp hc'
    nlinarith
  · apply (div_le_iff₀ hη).mp
    exact Nat.le_ceil _
#print axioms row_sampling_ceiling

#print axioms row_sampling_lemma
end Paper01.RowSampling

