import FrontTerminal
import FrontWorld
import FrontEncoding
import SearchWitness

/-! The simulated row strategy cannot concentrate on the last hidden row. -/
namespace Paper01.FrontSearchMass
open Finset FrontDigit FrontEncoding HiddenPath.Search
open scoped Classical
noncomputable section

abbrev lastRole (h l : ℕ) : Rows h l := .inl (Fin.last h)

theorem hidden {h l m R : ℕ} [NeZero m] (hR : R ≤ h*(l+1))
    (x : World h l m → Mixed (Fin (dimension h l m)))
    (visible_output : ∀ u w, FrontDigit.key R u = FrontDigit.key R w → x u = x w)
    {γ : ℝ} (hg : 0 < γ) :
    ((univ.filter fun w : World h l m =>
      γ ≤ (x w).weight (rowIndex (lastRole h l) (row w (lastRole h l)))).card : ℝ) ≤
      (Fintype.card (World h l m) : ℝ) / (γ * ((m^(l+1) : ℕ) : ℝ)) := by
  classical
  let r := lastRole h l
  let i : Ix h l := Sum.inl r
  have hi : i ∉ FrontDigit.visible h l R := by
    intro hi
    exact (not_lt.mpr hR) (mem_filter.mp hi).2
  let X (w : World h l m) (a : Dom m i) := (x w).weight (rowIndex r a)
  have norm (w : World h l m) : ∑ a, X w a ≤ 1 := by
    let emb (a : Fin (m^(l+1))) : Fin (dimension h l m) := rowIndex r a
    have inj : Function.Injective emb := by
      intro a b eq
      have p := congrArg (rowCode h l m) eq
      simpa [emb] using p
    change ∑ a, (x w).weight (emb a) ≤ 1
    calc
      _ = ∑ j ∈ univ.image emb, (x w).weight j :=
        (sum_image (fun a _ b _ eq => inj eq)).symm
      _ ≤ ∑ j, (x w).weight j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (x w).nonneg j)
      _ = 1 := (x w).total
  have inv (u w : World h l m)
      (H : FrontFiber.KeyEq (FrontDigit.visible h l R) u w) : X u = X w := by
    have hx := visible_output u w (FrontFiber.key_eq.mpr H)
    simp only [X, hx]
  have result := FrontFiber.terminal_mass (Z:=Dom (h:=h) (l:=l) m) _ hi
    (Classical.choice (instDomNonempty (m:=m) i)) X (fun w a => (x w).nonneg _) norm inv γ
  have p : 0 < m^(l+1) := Nat.pow_pos (NeZero.pos m)
  apply (le_div_iff₀ (mul_pos hg (by exact_mod_cast p))).2
  have cardDom : Fintype.card (Dom m i) = m^(l+1) := Fintype.card_fin _
  rw [cardDom] at result
  convert! result using 1 <;> congr!

end
end Paper01.FrontSearchMass
