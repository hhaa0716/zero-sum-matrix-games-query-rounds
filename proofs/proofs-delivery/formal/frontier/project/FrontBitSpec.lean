import FrontSearchCore

/-! Binary finite witnesses have a fixed replication factor depending on
the number of gates, and the same collision scale as their rational boards. -/
namespace Paper01.FrontBitSpec
open BinaryReduction.WholeWindow Paper01.ValueQueryModel

abbrev size (h L m : ℕ) := ((h*L+1)*m^L)*(2*h)

theorem size_pos {h L m : ℕ} (hh : 0<h) (hm : 0<m) : 0<size h L m := by
  dsimp only [size]
  positivity

def Hard (h L m R : ℕ) (s : ℝ) (hh : 0<h) (hm : 0<m) : Prop :=
  let n := size h L m
  letI : NeZero n := ⟨(size_pos hh hm).ne'⟩
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (A : Bool → W → MatrixInput n),
    (∀ bit w, Allowed .binary (A bit w)) ∧
    (∀ w, FrontTransfer.val (A false w) + 1/(2*(h:ℝ)*((h:ℝ)*L+1)) ≤
      FrontTransfer.val (A true w)) ∧
    FrontTransfer.Coupled A R (1/((m:ℝ)^L*m)) ∧
    FrontTransfer.SearchHard (A true) R s (1/((m:ℝ)^L*m))
      (1/((m:ℝ)^L*FrontSearchCore.mass h L s))

end Paper01.FrontBitSpec
