import Batch2Session
import Batch2Machine
import Batch2Final

/-! From an arbitrary grid prior to an actual legal finite simulator.
The state and middle state each consist of one grid input. -/
namespace Batch2
open BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {n T B K J : ℕ} {U : ℝ}

namespace Run
variable {G : Type} [Fintype G] [Nonempty G] [NeZero n] [NeZero T]
variable {p : G → ℝ} {v : Table G n T}

def implementation (A : G → Board n) (B K : ℕ) (hb : 0 < B) (hk : 0 < K)
    (bounds : ∀ a c, A a c ∈ Set.Icc (0:ℚ) 1)
    (hp : Prob p) (hv : ∀ k, Prob (v k)) (e : fitsTable p A B K (benchmark A) v) :
    Simulator G G A p T B K where
  Ω := World p v
  H := View G n T
  D := Tape G n T
  μ := μ p v
  F := history A B K
  d := delays A B K
  left := side A B K false
  right := side A B K true
  play := session A B K hp hv bounds e
  input := input
  tape := tape
  q := draw v
  prob := draw_prob hv
  law := integral hp hv
  board := fun _ => rfl
  program d := (⟨A,d⟩ : Replay G n T B K).machine
  matchPath w hm := Replay.machine_result (r:=⟨A,tape w⟩)
    hv (tape_pos hp w) hb hk (input w) (m:=cap T B) hm

theorem for_prior (A : G → Board n) (hb : 0 < B) (hk : 0 < K)
    (bounds : ∀ a c, A a c ∈ Set.Icc (0:ℚ) 1) (hp : Prob p) :
    Nonempty (Simulator G G A p T B K) := by
  obtain ⟨v,hv,e⟩ := policy A B K hp (benchmark (T:=T) A)
  exact ⟨implementation A B K hb hk bounds hp hv e⟩

#print axioms implementation
#print axioms for_prior
end Run

theorem board_unit (hJ : 0 < J) (i : Grid n J) (c : Cell n) :
    board i c ∈ Set.Icc (0:ℚ) 1 := by
  unfold board
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.le_of_lt_succ (i c).isLt

theorem exists_simulator [NeZero n] [NeZero T]
    (h : Parameters n T B K U) (hJ : 0 < J) :
    ∃ S M : Type, ∀ p, Prob p → Nonempty (Simulator S M (@board n J) p T B K) :=
  ⟨Grid n J,Grid n J,fun _ hp => Run.for_prior _ h.b h.k (board_unit hJ) hp⟩

#print axioms board_unit
#print axioms exists_simulator
end
end Batch2

