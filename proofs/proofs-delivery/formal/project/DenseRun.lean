import DenseTransfer
import DensePotential
import InverseMix

/-! Section 4: concrete observed-row history, threshold marks, and the transfer
from local LP and sampling certificates to the guarantee of a complete feasible
threshold trial. Rows marked at one step are read before the next. -/
namespace Paper01.Upper.DenseRun
open Finset Paper01.DensePotential
open scoped BigOperators
noncomputable section
abbrev DTdot {S : Type*} [Fintype S] := @DenseTransfer.dot S _
abbrev Prob {S : Type*} [Fintype S] := @DenseTransfer.Simplex S _

def known {I : Type*} (initial : Set I) (emp est : ℕ → I → ℝ)
    (v δ : ℝ) (t : ℕ) : Set I :=
  {i | i ∈ initial ∨ ∃ u < t, emp u i ≠ 0 ∨ v + 4*δ < est u i}

theorem known_mono {I : Type*} {initial : Set I} {emp est : ℕ → I → ℝ}
    {v δ : ℝ} {t t' : ℕ} (h : t ≤ t') :
    known initial emp est v δ t ⊆ known initial emp est v δ t' := by
  rintro i (hi | ⟨u, hu, hx⟩)
  · exact Or.inl hi
  · exact Or.inr ⟨u, lt_of_lt_of_le hu h, hx⟩

def feasible {I J : Type*} [Fintype J] (A : I → J → ℝ) (B : Set I)
    (v : ℝ) (p : J → ℝ) := Prob p ∧ ∀ i ∈ B, DTdot p (A i) ≤ v

theorem feasible_segment {I J : Type*} [Fintype J] {A : I → J → ℝ} {B : Set I}
    {v α : ℝ} {p q : J → ℝ} (hp : feasible A B v p) (hq : feasible A B v q)
    (hl : 0 ≤ α) (hr : α ≤ 1) :
    feasible A B v (fun j => p j + α * (q j - p j)) := by
  have eqv (j : J) : p j + α*(q j-p j) = (1-α)*p j + α*q j := by ring
  simp only [eqv]
  have hl' : 0 ≤ 1-α := by linarith
  refine ⟨⟨fun j => add_nonneg (mul_nonneg hl' (hp.1.1 j)) (mul_nonneg hl (hq.1.1 j)), ?_⟩, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.1.2, hq.1.2]
    ring
  · intro i hi
    change (∑ j, ((1-α)*p j+α*q j)*A i j) ≤ v
    calc
      _ = (1-α)*DTdot p (A i) + α*DTdot q (A i) := by
        unfold DTdot DenseTransfer.dot
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1-α)*v + α*v := add_le_add
        (mul_le_mul_of_nonneg_left (hp.2 i hi) hl') (mul_le_mul_of_nonneg_left (hq.2 i hi) hl)
      _ = v := by ring

/-- One successful, non-terminating threshold trial. The forecast is an
estimated payoff. No upper bound on its number of high coordinates, on repeated
markings, on total clipping, or on the output error is part of these data. -/
structure Trace (n T L m : ℕ) (A : Fin n → Fin n → ℝ) (v δ b : ℝ) where
  initial : Set (Fin n)
  columns : ℕ → Set (Fin n)
  center : ℕ → Fin n → ℝ
  strategy : ℕ → Fin n → ℝ
  dual : ℕ → Fin n → ℝ
  empirical : ℕ → Fin n → ℝ
  estimate : ℕ → Fin n → ℝ
  value : ℕ → ℝ
  center_prob : ∀ t, Prob (center t)
  center_feasible : ∀ t ≤ T, feasible A (known initial empirical estimate v δ t) v (center t)
  center_min : ∀ t < T, ∀ z, feasible A (known initial empirical estimate v δ t) v z →
    potential L (center t) ≤ potential L z
  candidate : ∀ t < T, feasible A (known initial empirical estimate v δ t) (v+δ) (strategy t)
  primal : ∀ t < T, ∀ i, DTdot (strategy t)
    (DenseTransfer.filled A (known initial empirical estimate v δ t) (columns t) i) ≤ value t
  dual_lower : ∀ t < T, ∀ z, feasible A (known initial empirical estimate v δ t) (v+δ) z →
    value t ≤ DTdot z (fun j => DTdot (dual t) (fun i =>
      DenseTransfer.filled A (known initial empirical estimate v δ t) (columns t) i j))
  empirical_prob : ∀ t < T, Prob (empirical t)
  empirical_accurate : ∀ t < T, ∀ j, |DTdot (dual t) (fun i =>
      DenseTransfer.filled A (known initial empirical estimate v δ t) (columns t) i j) -
    DTdot (empirical t) (fun i =>
      DenseTransfer.filled A (known initial empirical estimate v δ t) (columns t) i j)| ≤ δ
  estimate_accurate : ∀ t < T, ∀ i, |estimate t i - DTdot (strategy t) (A i)| ≤ δ
  covered : ∀ t < T, DenseTransfer.ColumnCover A (columns t)
    (fun j => (2:ℝ)^m*((center t j+b)/2)) δ

abbrev observed {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (t : ℕ) :=
  known r.initial r.empirical r.estimate v δ t

def marks {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (i : Fin n) : Finset (Fin T) :=
  univ.filter (fun t => v+4*δ < r.estimate t i)

theorem at_most_one_mark {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (hδ : 0 ≤ δ) (i : Fin n) : (marks r i).card ≤ 1 := by
  have impossible {u t : Fin T} (hu : u ∈ marks r i) (ht : t ∈ marks r i) (hut : u < t) : False := by
    have hi : i ∈ observed r t := Or.inr ⟨u, hut, Or.inr (mem_filter.mp hu).2⟩
    have hf := (r.candidate t t.isLt).2 i hi
    have ha := (abs_le.mp (r.estimate_accurate t t.isLt i)).2
    linarith [(mem_filter.mp ht).2]
  apply card_le_one.mpr
  intro u hu t ht
  rcases lt_trichotomy u t with hl | he | hr
  · exact (impossible hu ht hl).elim
  · exact he
  · exact (impossible ht hu hr).elim

theorem marked_count {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (K : ℕ) (t : Fin T)
    (row_good : ∀ y, feasible A r.initial (v+δ) y →
      (univ.filter (fun i => v+3*δ < DTdot y (A i))).card ≤ K) :
    (univ.filter (fun i => v+4*δ < r.estimate t i)).card ≤ K := by
  apply le_trans (card_le_card ?_) (row_good (r.strategy t) ⟨(r.candidate t t.isLt).1,
    fun i hi => (r.candidate t t.isLt).2 i (Or.inl hi)⟩)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  linarith [(mem_filter.mp hi).2, (abs_le.mp (r.estimate_accurate t t.isLt i)).2]

theorem step_seg_min {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) {t : ℕ} (ht : t<T) (z : ℝ) (hz : 0≤z) (hz' : z≤1) :
    potential L (r.center t) ≤ potential L (fun j => r.center t j+
      z*(r.center (t+1) j-r.center t j)) := by
  apply r.center_min t ht
  apply feasible_segment (r.center_feasible t ht.le) _ hz hz'
  have h := r.center_feasible (t+1) (by omega)
  exact ⟨h.1, fun i hi => h.2 i (known_mono (Nat.le_succ t) hi)⟩

theorem payoff_eq {n : ℕ} (A : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    InverseMix.rowPay A y i = DTdot y (A i) := by
  simp only [InverseMix.rowPay, DTdot, DenseTransfer.dot, mul_comm]

/-- Transfer across the *actual* update, including the newly queried support
of empirical dual weights and the LP-feasible last center at time T. -/
theorem local_charge {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hb : 0<b)
    (t : Fin T) : r.value t ≤ v+2*δ+clipped m b (r.center t) (r.center (t+1:ℕ)) := by
  have hn := r.center_feasible ((t:ℕ)+1) (by omega)
  apply DenseTransfer.transfer (observed r t) (observed r ((t:ℕ)+1)) (r.columns t)
    (known_mono (Nat.le_succ _)) hA _ (fun j =>
      mul_nonneg (by positivity) (by linarith [(r.center_prob t).1 j] : 0 ≤ (r.center t j+b)/2))
    (r.covered t t.isLt) hn.1 hn.2 (r.empirical_prob t t.isLt) _
    (fun z hz hz' => r.dual_lower t t.isLt z ⟨hz,hz'⟩) (r.empirical_accurate t t.isLt)
  intro i hi
  by_contra hc
  exact hi (Or.inr ⟨t, Nat.lt_succ_self _, Or.inl hc⟩)

/-- Composition of the LP, sampling, dyadic potential, and inverse-weight
mixing lemmas. Tolerance delta, grid and exponent can be specialized separately. -/
theorem good_trace_column {n T L m : ℕ} {A : Fin n → Fin n → ℝ} {v δ b : ℝ}
    (r : Trace n T L m A v δ b) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hT : 0<T) (hδ : 0<δ) (hb : 0<b) (hg : (2:ℝ)⁻¹^L ≤ b)
    (hm : 4<m) {C : ℝ} (hC : 2*((L:ℝ)+1) ≤ ((m-4 : ℕ):ℝ)*C) :
    let y := InverseMix.denseMix (T:=T) (fun t => r.strategy t) (fun t => r.value t) v δ
    Prob y ∧ ∀ i, DTdot y (A i) ≤ v+5*δ+(C+3*T*δ)/(T:ℝ)^2 := by
  have total := clipping_total (L:=L) (m:=m) (T:=T) b r.center
    (fun t => (r.center_prob t).1) (fun t => (r.center_prob t).2)
    hb hg hm.le (fun _ ht => step_seg_min r ht)
  have pos : 0 < ((m-4 : ℕ):ℝ) := by exact_mod_cast (by omega : 0<m-4)
  have bound : (∑ t : Fin T, clipped m b (r.center t) (r.center ((t:ℕ)+1))) ≤ C := by
    rw [Fin.sum_univ_eq_sum_range (f := fun t => clipped m b (r.center t) (r.center (t+1)))]
    exact le_of_mul_le_mul_left (total.trans hC) pos
  obtain ⟨hy, hpay⟩ := InverseMix.dense_trial_mixture (H:=1) hT A (fun t => r.strategy t)
    (fun t => r.value t) (fun t => clipped m b (r.center t) (r.center ((t:ℕ)+1))) (marks r)
    v δ C hδ (fun t => (r.candidate t t.isLt).1)
    (fun _ => sum_nonneg fun _ _ => le_max_right _ _) bound (local_charge r hA hb)
    (fun t i => (payoff_eq ..).trans_le (DenseTransfer.true_primal_le (observed r t)
      (r.columns t) (fun i j => (hA i j).2) (r.candidate t t.isLt).1 (r.primal t t.isLt) i))
    (fun i t h => by
      rw [payoff_eq]
      have low : r.estimate t i ≤ v+4*δ := le_of_not_gt (fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩))
      linarith [(abs_le.mp (r.estimate_accurate t t.isLt i)).1])
    (at_most_one_mark r hδ.le)
  refine ⟨hy, fun i => ?_⟩
  simpa only [payoff_eq, Nat.cast_one, one_mul] using hpay i

#print axioms good_trace_column
#print axioms marked_count
end
end Paper01.Upper.DenseRun
