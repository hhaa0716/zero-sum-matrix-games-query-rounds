import Batch2Law

/-! Positive-support probability space for any input prior. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section

variable {G : Type} {n T t : ℕ} [Fintype G]
variable {v : Table G n T} {p : G → ℝ}

def law (p : G → ℝ) (v : Table G n T) := joint p (fun _ => draw v)
abbrev World (p : G → ℝ) (v : Table G n T) := Pos (law p v)
def μ (p : G → ℝ) (v : Table G n T) := positive (law p v)
def input (w : World p v) := w.val.1
def tape (w : World p v) := w.val.2

theorem support_prob (hp : Prob p) (hv : ∀ h, Prob (v h)) : Prob (μ p v) :=
  pos_prob (joint_prob hp (fun _ => draw_prob hv))

theorem tape_pos (hp : Prob p) (w : World p v) : 0 < draw v (tape w) :=
  pos_of_mul_pos_right w.property (hp.1 _)

theorem integral (hp : Prob p) (hv : ∀ h, Prob (v h)) (f : G → Tape G n T → ℝ) :
    E (μ p v) (fun w => f (input w) (tape w)) = E p (fun a => E (draw v) (f a)) :=
  (pos_E (joint_prob hp (fun _ => draw_prob hv)) (fun x => f x.1 x.2)).trans
    (Lot.split p _ (fun x => f x.1 x.2))

variable [NeZero n] (A : G → Board n) (B K : ℕ)
def route (w : World p v) := path A B K (input w) (tape w)
def history (t : ℕ) (w : World p v) := view A B K t (input w) (route A B K w)
def keyAt (t : ℕ) (w : World p v) := addr A B K t (input w) (route A B K w)
def Z (s : Bool) (t : ℕ) (w : World p v) := v (s,keyAt A B K t w)
def delays (w : World p v) := charge (route A B K w)

theorem history_iff {w w' : World p v} :
    history A B K t w = history A B K t w' ↔ keyAt A B K t w = keyAt A B K t w' :=
  addr_iff.symm

theorem world_public :
    Clock.Public (history (p:=p) (v:=v) A B K) (delays A B K) :=
  pub A B K input (route A B K)

#print axioms integral
#print axioms world_public
end
end Batch2.Run

