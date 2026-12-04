import SingleLog.CumulativeBounds
import IntervalSolver

/-! Decode a strategy pair and value estimate from the same run of the
cumulative specialist scanner. The row and column mixtures omit opposite
extrema of its observed paired payoffs. -/
namespace Paper01.SingleLog.CumulativeOutput
open Finset RectangleRun CumulativeScan CumulativeBounds
open Paper01.Upper.IntervalSolver
open scoped BigOperators
noncomputable section
variable {n T K m : ℕ} {W Y : Type}

private theorem score_erase (gain : ℕ → Fin n → ℚ) (i : Fin n) (q : Fin T) :
    FirstHit.score (omitted gain i q) T = ∑ a ∈ univ.erase q, (gain a i : ℝ) := by
  rw [FirstHit.score, ← Fin.sum_univ_eq_sum_range,
    ← sum_erase_add univ (fun a : Fin T => omitted gain i q a) (mem_univ q)]
  have zero : omitted gain i q q = 0 := by simp [omitted]
  rw [zero, add_zero]
  apply sum_congr rfl
  intro a ha
  have h : q.val ≠ a.val := fun eq => (mem_erase.mp ha).1 (Fin.ext eq.symm)
  simp only [omitted, if_neg h]

private def loStage (f : Fin T → ℚ) (h : 0<T) : Fin T :=
  (exists_mem_eq_inf' (s:=univ) ⟨⟨0,h⟩,mem_univ _⟩ f).choose
private def hiStage (f : Fin T → ℚ) (h : 0<T) : Fin T :=
  (exists_mem_eq_sup' (s:=univ) ⟨⟨0,h⟩,mem_univ _⟩ f).choose

private theorem loStage_val (f : Fin T → ℚ) (h : 0<T) :
    f (loStage f h) = univ.inf' ⟨⟨0,h⟩,mem_univ _⟩ f :=
  (exists_mem_eq_inf' (s:=univ) ⟨⟨0,h⟩,mem_univ _⟩ f).choose_spec.2.symm
private theorem hiStage_val (f : Fin T → ℚ) (h : 0<T) :
    f (hiStage f h) = univ.sup' ⟨⟨0,h⟩,mem_univ _⟩ f :=
  (exists_mem_eq_sup' (s:=univ) ⟨⟨0,h⟩,mem_univ _⟩ f).choose_spec.2.symm

private def sumBase (f : Fin T → ℚ) : ℝ := ∑ t, (f t : ℝ)
private def common (f : Fin T → ℚ) (h : 0<T) : ℝ :=
  sumBase f - f (loStage f h) - f (hiStage f h)

private theorem sum_erase_base (f : Fin T → ℚ) (q : Fin T) :
    (∑ a ∈ univ.erase q, (f a : ℝ)) = sumBase f - f q := by
  exact eq_sub_of_add_eq (sum_erase_add univ (fun a => (f a:ℝ)) (mem_univ q))

private def rowPay (L : Local n T K m W Y) (A : Table n) (i : Fin n) (a : Fin T) : ℝ :=
  (∑ z, (A (i,(L.selections A a).col z):ℝ))/K
private def colPay (L : Local n T K m W Y) (A : Table n) (j : Fin n) (a : Fin T) : ℝ :=
  (∑ z, (A ((L.selections A a).row z,j):ℝ))/K

private theorem row_score (L : Local n T K m W Y) (A : Table n) (i : Fin n) (q : Fin T) :
    FirstHit.score (omitted (rowDelta L A) i q) T =
      (∑ a ∈ univ.erase q, rowPay L A i a) - (sumBase (base L A) - base L A q) := by
  rw [score_erase, ← sum_erase_base, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp [rowDelta, rowGain, rowPay, base]

private theorem col_score (L : Local n T K m W Y) (A : Table n) (j : Fin n) (q : Fin T) :
    FirstHit.score (omitted (colDelta L A) j q) T =
      (sumBase (base L A) - base L A q) - ∑ a ∈ univ.erase q, colPay L A j a := by
  rw [score_erase, ← sum_erase_base, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp [colDelta, colGain, colPay, base]

private theorem security_sums (L : Local n T K m W Y) (A : Table n)
    (hT : 0<T) (hK : 0<K) (hA : ∀ c, 0≤A c ∧ A c≤1) {R : ℝ} (hR : 0≤R)
    (hr : AwakeBound (T:=T) (fun a => L.algorithm.rows (L.algorithm.stage A a)) (rowDelta L A) R)
    (hc : AwakeBound (T:=T) (fun a => L.algorithm.cols (L.algorithm.stage A a)) (colDelta L A) R)
    (i : Fin n) :
    (∑ a ∈ univ.erase (hiStage (base L A) hT), rowPay L A i a) ≤
        common (base L A) hT + 1 + 2*R ∧
    common (base L A) hT - 2*R ≤
        ∑ a ∈ univ.erase (loStage (base L A) hT), colPay L A i a := by
  have up := (cumulative_deviations L A hT hK hA hR hr hc i (hiStage (base L A) hT)).1
  have low := (cumulative_deviations L A hT hK hA hR hr hc i (loStage (base L A) hT)).2
  rw [row_score] at up
  rw [col_score] at low
  have hl : base L A (loStage (base L A) hT) = leastBase L A hT := loStage_val _ _
  have hh : base L A (hiStage (base L A) hT) = greatestBase L A hT := hiStage_val _ _
  simp only [common, hl, hh] at *
  constructor <;> linarith only [up,low]

private def stageMix (p : Fin K → Fin n) (hK : 0<K) : Mix (Fin n) :=
  ⟨fun i => (∑ z, if i=p z then (1:ℝ) else 0) / K,
   fun i => div_nonneg (sum_nonneg (fun z _ => by positivity)) (by positivity), by
    rw [← sum_div, sum_comm]
    simp [hK.ne']⟩

private theorem mean_stageMix (p : Fin K → Fin n) (hK : 0<K) (f : Fin n → ℝ) :
    mean (stageMix p hK) f = (∑ z, f (p z)) / K := by
  unfold mean stageMix
  simp only
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp [ite_mul]

/-- Equal weight for every selection slot outside the omitted stage. -/
def trimMix (α : Fin T → Fin K → Fin n) (skip : Fin T)
    (hT : 1<T) (hK : 0<K) : Mix (Fin n) :=
  ⟨fun i => (∑ a ∈ univ.erase skip, (stageMix (α a) hK).val i) / ((T:ℝ)-1),
   fun i => div_nonneg (sum_nonneg (fun a _ => (stageMix (α a) hK).property.1 i))
     (sub_nonneg.mpr (by exact_mod_cast hT.le)), by
    rw [← sum_div, sum_comm]
    simp only [(fun t => (stageMix (α t) hK).property.2), sum_const, nsmul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ skip), card_univ, Fintype.card_fin]
    have pos : (1:ℝ)<T := by exact_mod_cast hT
    rw [Nat.cast_sub (by omega : 1≤T), Nat.cast_one, div_self (sub_ne_zero.mpr pos.ne')]
  ⟩

theorem mean_trimMix (α : Fin T → Fin K → Fin n) (skip : Fin T)
    (hT : 1<T) (hK : 0<K) (f : Fin n → ℝ) :
    mean (trimMix α skip hT hK) f =
      (∑ a ∈ univ.erase skip, ((∑ z, f (α a z)) / K)) / ((T:ℝ)-1) := by
  unfold mean trimMix
  simp only
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp only [← mean_stageMix _ hK f, mean]

open Paper01.Upper.CausalCompiler
open BinaryReduction.CrossOracleCompiler

/-- The selected labels and observed mean paired payoff at every stage.
The final stage contributes only its rectangle answers. -/
structure TraceData (n T K : ℕ) where
  row : Fin T → Fin K → Fin n
  col : Fin T → Fin K → Fin n
  value : Fin T → ℚ

def observe (L : Local n T K m W Y) (A : Table n) : TraceData n T K where
  row := fun a => (L.selections A a).row
  col := fun a => (L.selections A a).col
  value := fun a => baseline (L.selections A a)
    (Algorithm.mask (L.algorithm.rectangle (L.algorithm.stage A a)) A)

theorem observe_value_eq (L : Local n T K m W Y) (A : Table n) (a : Fin T)
    (inside : ∀ z, ((L.selections A a).row z,(L.selections A a).col z) ∈
      L.algorithm.rectangle (L.algorithm.stage A a)) :
    (observe L A).value a = CumulativeBounds.base L A a := by
  simp only [observe, CumulativeBounds.base, baseline, Algorithm.mask, if_pos (inside _)]

/-- Agreement through the last rectangle determines every selection and
every paired payoff read by the recorded procedure. -/
theorem observe_causal (L : Local n T K m W Y) (hT : 0<T) :
    Causal (fun _ => True) (plan L.algorithm.batch) (observe L) (2*T-1) := by
  refine ⟨(L.algorithm.causal (2*T-1)).next, ?_⟩
  intro A B _ _ agreeAll
  have data (a : Fin T) :
      L.selections A a = L.selections B a ∧
      Algorithm.mask (L.algorithm.rectangle (L.algorithm.stage A a)) A =
        Algorithm.mask (L.algorithm.rectangle (L.algorithm.stage B a)) B := by
    have horizon : 2*a.val+1 ≤ 2*T-1 := by have := a.isLt; omega
    have pos := L.algorithm.position_agree (A:=A) (B:=B) (2*a.val+1)
      (fun j hj => agreeAll j (by omega))
    rw [L.algorithm.position_odd A, L.algorithm.position_odd B] at pos
    have eq := Prod.mk.inj (Sum.inr.inj pos)
    refine ⟨eq.2,?_⟩
    rw [← eq.1]
    funext p
    by_cases hp : p ∈ L.algorithm.rectangle (L.algorithm.stage A a)
    · have mem : p ∈ plan L.algorithm.batch A (2*a.val) := by
        simpa only [plan, Finset.mem_toList, (L.algorithm.last_rectangle A a).1] using hp
      simpa only [Algorithm.mask, if_pos hp] using agreeAll (2*a.val) (by omega) p mem
    · simp only [Algorithm.mask, if_neg hp]
  unfold observe
  congr 1
  · funext a
    rw [(data a).1]
  · funext a
    rw [(data a).1]
  · funext a
    rw [(data a).1, (data a).2]

/-- The certificate is computed from selected labels and the paired mean
payoff in each stage. No true security level enters its endpoints. -/
def report (tr : TraceData n T K) (hT : 1<T) (hK : 0<K) (R : ℝ) :
    Paper01.Upper.IntervalSolver.State (Fin n) (Fin n) :=
  let h : 0<T := by omega
  let c := common tr.value h
  ⟨(c-2*R)/((T:ℝ)-1), (c+1+2*R)/((T:ℝ)-1),
    trimMix tr.row (loStage tr.value h) hT hK, trimMix tr.col (hiStage tr.value h) hT hK⟩

/-- In particular the value estimate itself is independent of the regret bound. -/
theorem midpoint_report (tr : TraceData n T K) (hT : 1<T) (hK : 0<K) (R R' : ℝ) :
    midpoint (report tr hT hK R) = midpoint (report tr hT hK R') := by
  simp only [Paper01.Upper.IntervalSolver.midpoint, report]
  ring

def payoff (A : Table n) (i j : Fin n) : ℝ := A (i,j)

/-- A simultaneous estimate and full saddle-gap certificate on the input
used for the scan. The feasibility premise puts the sampled paired
entries in the rectangles already returned by the oracle. -/
theorem joint_output [NeZero n] (L : Local n T K m W Y) (A : Table n)
    (hT : 1<T) (hK : 0<K) (hA : ∀ c, 0≤A c ∧ A c≤1) {R s : ℝ} (hR : 0≤R)
    (hr : AwakeBound (T:=T) (fun a => L.algorithm.rows (L.algorithm.stage A a)) (rowDelta L A) R)
    (hc : AwakeBound (T:=T) (fun a => L.algorithm.cols (L.algorithm.stage A a)) (colDelta L A) R)
    (inside : ∀ (a : Fin T) z, ((L.selections A a).row z,(L.selections A a).col z) ∈
      L.algorithm.rectangle (L.algorithm.stage A a))
    (target : 1+4*R ≤ s*((T:ℝ)-1)) :
    let b := report (observe L A) hT hK R
    fullGap (payoff A) b.row b.col ≤ s ∧ |midpoint b - gameValue (payoff A)| ≤ s/2 := by
  apply output_guarantee
  · have eq : (observe L A).value = base L A := funext fun a => observe_value_eq L A a (inside a)
    have ht : 0<T := by omega
    have pos : (0:ℝ)<(T:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hT)
    constructor
    · intro j
      simp only [report, eq, mean_trimMix]
      exact (div_le_div_iff_of_pos_right pos).mpr (security_sums L A ht hK hA hR hr hc j).2
    · intro i
      simp only [report, eq, mean_trimMix]
      exact (div_le_div_iff_of_pos_right pos).mpr (security_sums L A ht hK hA hR hr hc i).1
  · have pos : (0:ℝ)<(T:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hT)
    simp only [width, report, ← sub_div, div_le_iff₀ pos]
    linarith only [target]

#print axioms joint_output
end
end Paper01.SingleLog.CumulativeOutput
