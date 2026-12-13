import G7General
import M5TheoremOne
import Batch2Lot

/-! Actual mixed pair selected from the public history. Histories have most
recent observation first. The score here uses the deterministic feedback law,
a subclass of the bounded conditional-mean feedback model. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Past (n : ℕ) := List (Cell n × ℝ)
abbrev Strategy (n : ℕ) := Past n → Actions n
abbrev Loss (n : ℕ) := Fin n → Fin n → ℝ

def move (p : Actions n) (c : Cell n) : ℝ := p.1.val c.1 * p.2.val c.2

theorem move_ok (p : Actions n) : Prob (move p) :=
  Lot.joint_prob (q := fun _ => p.2.val) p.1.property (fun _ => p.2.property)

variable [NeZero n]

def gap (M : Loss n) (p : Actions n) : ℝ :=
  univ.sup' univ_nonempty (fun j => E p.1.val (fun i => M i j)) -
  univ.inf' univ_nonempty (fun i => E p.2.val (M i))

def score (π : Strategy n) (M : Loss n) (s : ℝ) : ℕ → Past n → ℝ
  | 0, h => if gap M (π h) ≤ s then 1 else 0
  | b+1, h => E (move (π h)) fun c => score π M s b ((c,M c.1 c.2)::h)

#print axioms move_ok
end
end Review.Manuscript.Observed
