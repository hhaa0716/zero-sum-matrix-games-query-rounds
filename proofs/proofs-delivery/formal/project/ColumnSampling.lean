import SamplingHit
import SamplingNet
import SamplingSeparation
import DenseTransfer
import Mathlib.Tactic

/-! Finite-product probability bound for a simultaneous column guarantee. -/
namespace Paper01.ColumnSampling

open Finset Paper01.SamplingHit
open scoped Classical

variable {J T K : Type*} [Fintype J]

/-- Failure probability under N weighted draws with replacement, with all
real-valued candidates inside the success predicate. -/
noncomputable def failureMass (N : ℕ) (p : J → ℝ) (success : (Fin N → J) → Prop) : ℝ :=
  ∑ w ∈ univ.filter (fun w => ¬ success w), drawWeight p w

/-- The upper level beyond each actual test value is one member of a finite
family. If the sample hits every heavy level, any implied success event holds
simultaneously. The number of levels per test is at most the number of columns. -/
theorem threshold_failure [Fintype T] [Nonempty T] [Nonempty J]
    (N : ℕ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (test : T → J → ℝ) (a ξ : ℝ) (hξ : 0 < ξ)
    (budget : Real.log ((Fintype.card T : ℝ) * (Fintype.card J : ℝ)) - Real.log ξ ≤ (N:ℝ)*a)
    (success : (Fin N → J) → Prop)
    (imp : ∀ w, (∀ t j, a ≤ ∑ c ∈ univ.filter (fun c => test t j < test t c), p c →
       ∃ r, test t j < test t (w r)) → success w) :
    failureMass N p success ≤ ξ := by
  classical
  let S (s : T × J) := univ.filter (fun c => test s.1 s.2 < test s.1 c)
  let F := univ.filter (fun s : T × J => a ≤ ∑ c ∈ S s, p c)
  have contained : (univ.filter (fun w => ¬ success w)) ⊆ F.biUnion (fun s => miss N (S s)) := by
    intro w hw
    by_contra ho
    apply (mem_filter.mp hw).2
    apply imp w
    intro t j heavy
    by_contra! hm
    apply ho
    refine mem_biUnion.mpr ⟨(t,j), mem_filter.mpr ⟨mem_univ _, heavy⟩, mem_miss.mpr ?_⟩
    exact fun r hr => (not_lt_of_ge (hm r)) (mem_filter.mp hr).2
  have below : failureMass N p success ≤ ∑ w ∈ F.biUnion (fun s => miss N (S s)), drawWeight p w := by
    unfold failureMass
    exact sum_le_sum_of_subset_of_nonneg contained (fun w _ _ => prod_nonneg (fun r _ => hp (w r)))
  refine below.trans ?_
  by_cases h0 : F.card = 0
  · have he := card_eq_zero.mp h0
    simpa [he] using hξ.le
  · have pos : 0 < F.card := Nat.pos_of_ne_zero h0
    apply any_miss_le_failure F S N p ht hp a ξ hξ pos (fun s hs => (mem_filter.mp hs).2)
    have limit : (F.card : ℝ) ≤ (Fintype.card T : ℝ) * (Fintype.card J : ℝ) := by
      exact_mod_cast (show F.card ≤ Fintype.card T * Fintype.card J from by
        rw [← Fintype.card_prod]; exact card_le_univ F)
    have hlog := Real.log_le_log (by exact_mod_cast pos) limit
    linarith

/-- Coalesce repeated sample positions into a nonnegative vector on the
original columns. This is the support convention used in the manuscript. -/
theorem coalesce [Fintype K] (sample : K → J) (w : K → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, j ∉ Set.range sample → v j = 0) ∧
      (∑ j, v j) = ∑ r, w r ∧ ∀ f : J → ℝ, (∑ j, v j*f j) = ∑ r, w r*f (sample r) := by
  classical
  let v (j : J) := ∑ r, if sample r = j then w r else 0
  refine ⟨v, fun j => sum_nonneg (fun r _ => by split_ifs; exact hw r; exact le_rfl), ?_, ?_, ?_⟩
  · intro j hj
    have h (r : K) : sample r ≠ j := fun he => hj ⟨r,he⟩
    simp [v,h]
  · unfold v
    rw [sum_comm]
    simp
  · intro f
    simp_rw [v, sum_mul]
    rw [sum_comm]
    simp [ite_mul]


#print axioms threshold_failure

variable {I : Type*} [Fintype I]

/-- The successful draw supports an approximation to every allowed u. The
choice of u may depend arbitrarily on the observed columns. -/
def Covers (A : I → J → ℝ) (p : J → ℝ) (D δ : ℝ) {N : ℕ} (ω : Fin N → J) : Prop :=
  ∀ u : J → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ D * p j) → (∑ j, u j) ≤ 1 →
    ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, j ∉ Set.range ω → v j = 0) ∧
      (∑ j, v j) = ∑ j, u j ∧ ∀ i, |(∑ j, u j * A i j) - ∑ j, v j * A i j| ≤ δ

/-- Full column-sampling lemma. Its hypotheses are only the ordinary payoff
and probability bounds, and the two explicit sample-size inequalities. -/
theorem column_sampling_lemma [Nonempty J]
    (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ)
    (k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    (netSize : 4 * Real.log (4 * (Fintype.card J : ℝ)) ≤ 2*(k:ℝ)*(δ/8)^2)
    (draws : (k:ℝ)*Real.log (2*(Fintype.card I:ℝ) + 1) + Real.log (Fintype.card J:ℝ) - Real.log ξ
      ≤ (N:ℝ)*(δ/(4*D))) :
    failureMass N p (Covers A p D δ) ≤ ξ := by
  classical
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let T := Fin k → Paper01.SamplingNet.Atom I
  let test (t : T) (j : J) : ℝ := (∑ r, Paper01.SamplingNet.atomScore A j (t r)) / (k:ℝ)
  have htcard : (Fintype.card T : ℝ) = (2*(Fintype.card I:ℝ)+1)^k := by
    exact_mod_cast (Paper01.SamplingNet.signed_net_card (I := I) k)
  have hJ : 0 < (Fintype.card J:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  apply threshold_failure N p hp ht test (δ/(4*D)) ξ hξ
  · rw [htcard, Real.log_mul (by positivity) hJ.ne', Real.log_pow]
    exact draws
  intro ω hit u nonneg dom total
  obtain ⟨w,hw,mass,approx⟩ := Paper01.DenseSampling.column_sample_weights A hA p u D δ hD hδ.le
    nonneg dom total ω test hit (fun z hz => by
      obtain ⟨t, h⟩ := Paper01.SamplingNet.signed_test_net A hA z hz (δ/8) (by positivity) hk netSize
      refine ⟨t, fun j => ?_⟩
      rw [abs_sub_comm]
      exact (h j).le)
  obtain ⟨v,hv,hsupp,hmom,hev⟩ := coalesce ω w hw
  exact ⟨v,hv,hsupp,hmom.trans mass,fun i => by rw [hev (A i)]; exact approx i⟩

#print axioms column_sampling_lemma

/-- Explicit integers that require no asymptotic hypotheses. The logarithm
counts all signed empirical tests and all column thresholds. -/
noncomputable def netSize (n : ℕ) (δ : ℝ) : ℕ :=
  ⌈(4 * Real.log (4*(n:ℝ))) / (2*(δ/8)^2)⌉₊ + 1

noncomputable def sampleSize (m n : ℕ) (D δ ξ : ℝ) : ℕ :=
  ⌈((netSize n δ:ℝ) * Real.log (2*(m:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ) /
    (δ / (4*D))⌉₊ + 1

/-- A direct instance of the column lemma at its explicit sample size. -/
theorem column_sampling_explicit [Nonempty J]
    (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) :
    failureMass (sampleSize (Fintype.card I) (Fintype.card J) D δ ξ) p (Covers A p D δ) ≤ ξ := by
  let n := Fintype.card J
  let m := Fintype.card I
  let k := netSize n δ
  let N := sampleSize m n D δ ξ
  have hk : 0 < k := by dsimp [k,netSize]; omega
  have hN : 0 < N := by dsimp [N,sampleSize]; omega
  apply column_sampling_lemma A hA p hp ht D δ ξ hD hδ hξ k N hk hN
  · have hd : 0 < 2*(δ/8)^2 := by positivity
    have bound := Nat.le_ceil ((4 * Real.log (4*(n:ℝ))) / (2*(δ/8)^2))
    have leK : (4 * Real.log (4*(n:ℝ))) / (2*(δ/8)^2) ≤ (k:ℝ) := by
      dsimp [k,netSize]
      push_cast
      linarith
    have h := (div_le_iff₀ hd).1 leK
    nlinarith
  · let U := (k:ℝ)*Real.log (2*(m:ℝ)+1) + Real.log (n:ℝ) - Real.log ξ
    have hd : 0 < δ / (4*D) := by positivity
    have bound := Nat.le_ceil (U / (δ/(4*D)))
    have leN : U / (δ/(4*D)) ≤ (N:ℝ) := by
      change U / (δ/(4*D)) ≤ ((⌈U / (δ/(4*D))⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith
    exact (div_le_iff₀ hd).1 leN

#print axioms column_sampling_explicit

omit [Fintype I] in
/-- The event in §2 is exactly the column-cover event consumed by the local
minimax-transfer bound in §3, including the realized range of the sample. -/
theorem covers_iff_transfer (A : I → J → ℝ) (p : J → ℝ) (D δ : ℝ)
    {N : ℕ} (ω : Fin N → J) :
    Covers A p D δ ω ↔ Paper01.Upper.DenseTransfer.ColumnCover A (Set.range ω) (fun j => D*p j) δ := by
  constructor
  · intro h u hu hm
    obtain ⟨v, hv, hs, hmass, herr⟩ := h u (fun j => (hu j).1) (fun j => (hu j).2) hm
    exact ⟨v, hv, hs, hmass, fun i => by rw [abs_sub_comm]; exact herr i⟩
  · intro h u hn hd hm
    obtain ⟨v, hv, hs, hmass, herr⟩ := h u (fun j => ⟨hn j,hd j⟩) hm
    exact ⟨v, hv, hs, hmass, fun i => by rw [abs_sub_comm]; exact herr i⟩

theorem transfer_cover_failure [Nonempty J]
    (A : I → J → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (D δ ξ : ℝ) (hD : 0 < D) (hδ : 0 < δ) (hξ : 0 < ξ) :
    failureMass (sampleSize (Fintype.card I) (Fintype.card J) D δ ξ) p
      (fun ω => Paper01.Upper.DenseTransfer.ColumnCover A (Set.range ω) (fun j => D*p j) δ) ≤ ξ := by
  simpa only [← covers_iff_transfer] using column_sampling_explicit A hA p hp ht D δ ξ hD hδ hξ

#print axioms transfer_cover_failure

end Paper01.ColumnSampling





