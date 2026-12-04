import DenseStage

/-! Updating the three fresh draw lists at an inner step preserves every prior
observed row and every prior success predicate. This is a statement about the
actual tape evaluator, not an extra causality hypothesis on sampling laws. -/

namespace Paper01.Upper.DensePrefix
open DenseStage
noncomputable section

abbrev Atom (n N k : ℕ) :=
  (Fin N → Fin n) × (Fin (k+1) → Fin n) × (Fin (k+1) → Fin n)

variable {n N k : ℕ}

def write (t : ℕ) (tape : Tape n N k) (a : Atom n N k) : Tape n N k where
  covered u := if u = t then a.1 else tape.covered u
  dualRows u := if u = t then a.2.1 else tape.dualRows u
  estimatedCols u := if u = t then a.2.2 else tape.estimatedCols u

@[simp] theorem write_covered_self (t : ℕ) (tape : Tape n N k) (a : Atom n N k) :
    (write t tape a).covered t = a.1 := by simp [write]
@[simp] theorem write_dualRows_self (t : ℕ) (tape : Tape n N k) (a : Atom n N k) :
    (write t tape a).dualRows t = a.2.1 := by simp [write]
@[simp] theorem write_estimatedCols_self (t : ℕ) (tape : Tape n N k) (a : Atom n N k) :
    (write t tape a).estimatedCols t = a.2.2 := by simp [write]

theorem localData_write_ne (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (a : Atom n N k) {j : ℕ} (hj : j ≠ t) :
    localData A B (write t tape a) v δ L j = localData A B tape v δ L j := by
  simp only [localData, write, if_neg hj]

theorem advance_write_ne (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (a : Atom n N k) {j : ℕ} (hj : j ≠ t) :
    advance A B (write t tape a) v δ L j = advance A B tape v δ L j := by
  simp only [advance, localData_write_ne A B tape v δ L t a hj]

theorem branchRows_write_before (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L t : ℕ) (a : Atom n N k) {j : ℕ} (hj : j ≤ t) :
    branchRows A initial (write t tape a) v δ L j = branchRows A initial tape v δ L j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [branchRows, ih (by omega : j ≤ t), advance_write_ne A _ tape v δ L t a (by omega : j ≠ t)]

theorem sampleGood_write_ne (A : Matrix n) (B : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m t : ℕ) (a : Atom n N k) {j : ℕ} (hj : j ≠ t) :
    SampleGood A B (write t tape a) v δ L m j ↔ SampleGood A B tape v δ L m j := by
  have hd := localData_write_ne A B tape v δ L t a hj
  have hcover : (write t tape a).covered j = tape.covered j := by simp [write, hj]
  constructor <;> intro h
  · rcases h with ⟨hc, he, hm⟩
    exact ⟨by simpa only [hd, hcover] using hc, by simpa only [hd, hcover] using he,
      by simpa only [hd] using hm⟩
  · rcases h with ⟨hc, he, hm⟩
    exact ⟨by simpa only [hd, hcover] using hc, by simpa only [hd, hcover] using he,
      by simpa only [hd] using hm⟩

/-- Only feasible rounds need new high-probability samples. The evaluator
still gives values to padded tape slots after an infeasible exit. -/
def validPrefix (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m j : ℕ) : Prop :=
  ∀ u < j, (RestrictedSolve.feasible A (branchRows A initial tape v δ L u) v).Nonempty →
    SampleGood A (branchRows A initial tape v δ L u) tape v δ L m u

theorem validPrefix_zero (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m : ℕ) : validPrefix A initial tape v δ L m 0 := by
  intro u hu
  omega

theorem validPrefix_write (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m j : ℕ) (a : Atom n N k)
    (prev : validPrefix A initial tape v δ L m j)
    (step : (RestrictedSolve.feasible A (branchRows A initial tape v δ L j) v).Nonempty →
      SampleGood A (branchRows A initial tape v δ L j) (write j tape a) v δ L m j) :
    validPrefix A initial (write j tape a) v δ L m (j+1) := by
  intro u hu
  have hle := Nat.le_of_lt_succ hu
  rw [branchRows_write_before A initial tape v δ L j a hle]
  rcases lt_or_eq_of_le hle with hlt | rfl
  · intro h
    exact (sampleGood_write_ne A _ tape v δ L m j a hlt.ne).mpr (prev u hlt h)
  · exact step

#print axioms validPrefix_write

end
end Paper01.Upper.DensePrefix
