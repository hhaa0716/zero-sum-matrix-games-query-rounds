import SingleLog.ScannerSpecialists

/-! Changing the order or multiplicity of initial labels has no effect on
any stage, scan, or query. The number of slots can change on each side as
long as its physical set of labels is retained. -/
namespace Paper01.SingleLog.ScannerSeedSets
open RectangleRun CumulativeScan ScannerSpecialists
open scoped Classical
noncomputable section
variable {n T K H M m m' : ℕ}

/-- Present any nonempty physical seed set to the query rule using n slots.
This permits deleting two row slots while retaining the complete column
sample, although the two original samples had different lengths. -/
def present (emptyDefault : Fin n) (S : Finset (Fin n)) (i : Fin n) : Fin n :=
  if i ∈ S then i else if h : S.Nonempty then h.choose else emptyDefault

theorem support_present (emptyDefault : Fin n) (S : Finset (Fin n)) (h : S.Nonempty) :
    support (present emptyDefault S) = S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases hj : j ∈ S
    · simpa only [present, if_pos hj] using hj
    · simpa only [present, if_neg hj, dif_pos h] using h.choose_spec
  · intro hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _, by simp [present, hi]⟩

theorem same_controller (rs cs : Fin m → Fin n) (rs' cs' : Fin m' → Fin n)
    (hm : 0<m) (hm' : 0<m') (hT : 1<T) (r : support rs = support rs')
    (c : support cs = support cs') (s : CumulativeScan.State n T (Wealth n T)) (A : Table n) :
    controller rs cs hm hT s A = controller rs' cs' hm' hT s A := by
  unfold controller
  congr 1
  · exact congrArg (· ∪ s.rowViol) r
  · exact congrArg (· ∪ s.colViol) c

theorem same_phase (rs cs : Fin m → Fin n) (rs' cs' : Fin m' → Fin n)
    (hm : 0<m) (hm' : 0<m') (hT : 1<T) (hH : 2^M ≤ H) (η : ℝ) (z : Ballots n T K H M)
    (r : support rs = support rs') (c : support cs = support cs') :
    phase rs cs hm hT hH η z = phase rs' cs' hm' hT hH η z := by
  funext s A
  simp only [phase, chosen, trace, same_controller rs cs rs' cs' hm hm' hT r c]

/-- Even on an unpromised input the raw algorithms agree as functions,
before the transcript is generated. -/
theorem same_queries (rs cs : Fin m → Fin n) (rs' cs' : Fin m' → Fin n)
    (hm : 0<m) (hm' : 0<m') (hT : 1<T) (hH : 2^M ≤ H) (η : ℝ) (z : Ballots n T K H M)
    (r : support rs = support rs') (c : support cs = support cs') :
    (scanner rs cs hm hT hH η z).algorithm = (scanner rs' cs' hm' hT hH η z).algorithm := by
  simp only [Local.algorithm, scanner, r, c, same_phase rs cs rs' cs' hm hm' hT hH η z r c]
  congr 1
  funext s d A
  simp only [Local.update, r, c]

#print axioms same_queries
end
end Paper01.SingleLog.ScannerSeedSets
