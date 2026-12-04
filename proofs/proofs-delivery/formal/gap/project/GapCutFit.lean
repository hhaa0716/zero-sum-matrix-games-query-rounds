import GapCutLocal
import GapCutRepresent

/-! Link the mass-preserving shell covers with the stage actually used in the
cut argument. The cumulative pools are numbered 1 through H+1; level zero
has zero cap, and is only used to write the telescoping shell formula. -/
namespace Paper01.GapCutFit
open GapCut GapCutLocal GapCutRepresent FrontBlind FrontCover Upper.DenseTransfer
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {H : ℕ}

def levels {K : Type*} (f : ℕ → K) (i : Fin (H+1)) := f (i.val+1)

theorem levels_monotone {K : Type*} [Preorder K] {f : ℕ → K} (hm : Monotone f) :
    Monotone (levels (H:=H) f) := fun _ _ hij => hm (Nat.succ_le_succ hij)

/-- On each side only one opponent payoff functional is needed here. A
uniform cover over all local opponent strategies provides this hypothesis
even though the selected saddle depends on both sets of first-batch draws. -/
theorem fits {K : Type*} [Fintype K] (f q : K → ℝ) (hq : Simplex q)
    (cap : ℕ → K → ℝ) (P : ℕ → Set K) (b δ : ℕ → ℝ)
    (zero : ∀ j, cap 0 j = 0) (capMono : ∀ j, Monotone (fun i => cap i j))
    (poolMono : Monotone P)
    (covers : ∀ t < H+1, ColumnCover (fun _ : Unit => f) (P (t+1)) (cap (t+1)) (δ t))
    (tails : ∀ i : Fin (H+1), tailMass q (cap (i.val+1)) ≤ b (i.val+1)) :
    ∃ z ∈ poly (levels (H:=H) P) (levels b),
      |dot q f - dot z f| ≤ ∑ a ∈ range (H+1), δ a := by
  obtain ⟨z,hz,hp,he⟩ := assemble (fun _ : Unit => f) q (H+1) cap P δ hq zero
    capMono poolMono covers
  refine ⟨z, ⟨hz,fun i => (hp (i.val+1) (by omega)).trans (tails i)⟩, ?_⟩
  rw [abs_sub_comm]
  exact he ()

/-- Plug the two independently obtained shell representations into the
deterministic stage. This direction does not assume independence. -/
theorem stage_represents {A : I → J → ℝ} {bs bl δ : ℝ} (S : Stage A bs bl)
    {u : I → ℝ} {z : J → ℝ}
    (rowFit : ∃ u' ∈ S.rows,
      |dot u (fun i => dot S.y (A i)) - dot u' (fun i => dot S.y (A i))| ≤ δ)
    (colFit : ∃ z' ∈ S.cols,
      |dot z (fun j => dot S.x (fun i => A i j)) -
       dot z' (fun j => dot S.x (fun i => A i j))| ≤ δ) :
    Represents S u z δ := by
  refine ⟨rowFit, ?_⟩
  obtain ⟨z',hz',h⟩ := colFit
  rw [dot_swap S.x z A, dot_swap S.x z' A] at h
  exact ⟨z', hz', h⟩

#print axioms fits
#print axioms stage_represents
end
end Paper01.GapCutFit
