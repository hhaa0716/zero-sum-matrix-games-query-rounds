import SingleLog.ScannerMicroGain
import SingleLog.SpecialistPrefix
import SingleLog.ScanDecoder

/-! Prefix gain certificates on the actual rounded cumulative scanner.
The observed stage-end total controls every specialist. The final
rectangle contributes its K updates even when its support is not scanned. -/
namespace Paper01.SingleLog.ScannerPrefixAccum
open Finset RectangleRun CumulativeBounds CumulativeScan
open ScannerSpecialists ScannerMicroGain StagePayoffSum
open scoped BigOperators Classical
noncomputable section

private theorem coord_le {I X : Type*} [Fintype I] {t : ℕ}
    {s : RoundedTrajectory.State I X} (h : RoundedTrajectory.valid t s) (p : I) :
    s.row p ≤ RoundedTrajectory.total s ∧ s.col p ≤ RoundedTrajectory.total s := by
  classical
  have low : (0:ℝ) ≤ 1/(2:ℝ)^t := by positivity
  have r (i : I) : 0 ≤ s.row i := low.trans (h.1 i).1
  have c (i : I) : 0 ≤ s.col i := low.trans (h.2 i).1
  have rr : s.row p ≤ ∑ i, s.row i := single_le_sum (fun i _ => r i) (mem_univ p)
  have cc : s.col p ≤ ∑ i, s.col i := single_le_sum (fun i _ => c i) (mem_univ p)
  unfold RoundedTrajectory.total
  exact ⟨rr.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => c i)),
    cc.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => r i))⟩

variable {n T K m M H : ℕ}

/-- The two awake bounds and rectangle membership hold simultaneously on
each tape whose actual phase-end wealth totals meet the stated cap. -/
theorem pathBounds (rs cs : Fin m → Fin n) (hm : 0<m) (hT : 1<T) (hK : 0<K)
    (hH : 2^M ≤ H) (η : ℝ) (hη : 0<η ∧ η≤1/2)
    (z : Ballots n T K H M) (A : Table n) (hA : ∀ c, 0≤A c ∧ A c≤1) (B : ℝ)
    (cap : ∀ k ≤ T, RoundedTrajectory.total ((scanner rs cs hm hT hH η z).algorithm.stage A k).memory ≤ B) :
    ScanDecoder.PathBounds (scanner rs cs hm hT hH η z) A (Real.log B/(η*K) + η*T) := by
  let L := scanner rs cs hm hT hH η z
  let x := atStep rs cs hm hT hH η z A
  have coord (a : ℕ) (ha : a≤T) (p : Copy n T) :
      (x a 0).row p ≤ B ∧ (x a 0).col p ≤ B := by
    have H := valid_atStep rs cs hm hT hH η z A ⟨hη.1.le,hη.2⟩ a 0
    have both := coord_le H p
    exact ⟨both.1.trans (cap a ha), both.2.trans (cap a ha)⟩
  refine ⟨?_, ?_, fun a j => inside rs cs hm hT hH η z A a j⟩
  · intro i q k hk
    let d (a : ℕ) (j : Fin K) := if i ∈ L.algorithm.rows (L.algorithm.stage A a) ∧ q.val ≠ a
      then rowDiff A (L.selections A a) i j else 0
    refine SpecialistPrefix.bound hK hη (fun a j => (x a j).row (i,q)) _ d rfl
      (fun _ => rfl) ?_ ?_ (masked_row_sum L A i q) (fun a ha => (coord a ha (i,q)).1) k hk
    · intro a j
      unfold d
      split
      · exact abs_le.mpr (rowDiff_mem A _ _ _ hA)
      · norm_num
    · intro a j
      exact row_step rs cs hm hT hH η z A hA a j i q
  · intro i q k hk
    let d (a : ℕ) (j : Fin K) := if i ∈ L.algorithm.cols (L.algorithm.stage A a) ∧ q.val ≠ a
      then colDiff A (L.selections A a) i j else 0
    refine SpecialistPrefix.bound hK hη (fun a j => (x a j).col (i,q)) _ d rfl
      (fun _ => rfl) ?_ ?_ (masked_col_sum L A i q) (fun a ha => (coord a ha (i,q)).2) k hk
    · intro a j
      unfold d
      split
      · exact abs_le.mpr (colDiff_mem A _ _ _ hA)
      · norm_num
    · intro a j
      exact col_step rs cs hm hT hH η z A hA a j i q

#print axioms pathBounds
end
end Paper01.SingleLog.ScannerPrefixAccum
