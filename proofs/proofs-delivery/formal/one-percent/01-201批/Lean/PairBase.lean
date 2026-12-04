import GuardReplay
import GuardPairPayoffs

/-! Finite uniform label and noise coordinates of the paired terminal boards. -/
namespace Paper01.PairBase
open NearSimulation
open scoped Classical
noncomputable section

abbrev Labels (n : ℕ) := NearSimulation.World n × Equiv.Perm (Fin n)
abbrev Noise (n d : ℕ) := Cell n → Fin d
abbrev World (n d : ℕ) := Labels n × Noise n d

variable {n d : ℕ}

def low (v : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (v.symm i).val < k

def term [NeZero n] (w : Labels n) : Fin n := w.1.2 0
def U (t : ℕ → ℕ) (r : ℕ) (w : Labels n) := low w.1.2 (t r)
def F (m : ℕ) (w : Labels n) := low w.2 m
def G (g : ℕ) (w : Labels n) := low w.2 g

def shell (r : ℕ) (t : ℕ → ℕ) (w : Labels n) (q : Cell n) : ℚ :=
  if (w.1.2.symm q.2).val < t 0 then NearBoards.board r t w.1.1 w.1.2 false q.1 q.2 else 1

def hit [NeZero d] (z : Noise n d) (q : Cell n) : Prop := z q = 0

def board [NeZero n] [NeZero d] (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (bit : Bool)
    (w : World n d) (i j : Fin n) : ℚ :=
  if j = term w.1 then
    if bit = true ∧ i ∈ G g w.1 then 1 else 0
  else if shell r t w.1 (i,j) = 1 ∨ hit w.2 (i,j) ∨
      (i ∈ F m w.1 ∧ j ∈ U t r w.1) then 1 else 0

def goodBackground [NeZero d] (g : ℕ) (w : World n d) : Prop :=
  ∀ j : Fin n, (g : ℝ) / (2 * (d : ℝ)) ≤
    (((G g w.1).filter fun i => hit w.2 (i,j)).card : ℝ)

theorem binary [NeZero n] [NeZero d] (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (bit : Bool)
    (w : World n d) : NearModel.Binary (board r t m g bit w) := by
  intro i j
  unfold board
  split <;> split <;> simp

@[simp] theorem mem_low (v : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    i ∈ low v k ↔ (v.symm i).val < k := by simp [low]

end
end Paper01.PairBase
