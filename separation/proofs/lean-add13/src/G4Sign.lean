import G4ExactModel

/-! Independent sign observations conditional on the action pair and history.
The matrix is fixed throughout an experiment, including repeated visits. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def alt (i : Fin n) (s : ℝ) : Loss n := fun j _ => if j=i then -3*s/2 else 0

def scoreSign [NeZero n] (π : Strategy n) (M : Loss n) (s : ℝ) : ℕ → Past n → ℝ
  | 0, h => if gap M (π h) ≤ s then 1 else 0
  | b+1, h => E (move (π h)) fun c =>
      ((1 + M c.1 c.2)/2) * scoreSign π M s b ((c,1)::h) +
      ((1 - M c.1 c.2)/2) * scoreSign π M s b ((c,-1)::h)

theorem alt_range (i j k : Fin n) {s : ℝ} (hs : 0<s) (hu : s<1/2) :
    -1 < alt i s j k ∧ alt i s j k < 1 := by
  unfold alt
  split <;> constructor <;> linarith

theorem sign_law {x : ℝ} (hx : -1 ≤ x) (hy : x ≤ 1) :
    0 ≤ (1+x)/2 ∧ 0 ≤ (1-x)/2 ∧
    (1+x)/2+(1-x)/2 = 1 ∧ (1+x)/2 * 1 + (1-x)/2 * (-1) = x := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

#print axioms alt_range
#print axioms sign_law
end
end Review.Manuscript.Observed
