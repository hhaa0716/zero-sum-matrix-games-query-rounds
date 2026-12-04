import FrontFiber

/-! Independent row addresses and independent letters of the hidden strings. -/
namespace Paper01.FrontDigit

open Finset
open scoped Classical
noncomputable section

abbrev Rows (h l : ℕ) := Fin (h+1) ⊕ (Fin h × Fin l)
abbrev Digits (h l : ℕ) := Fin h × Fin (l+1)
abbrev Ix (h l : ℕ) := Rows h l ⊕ Digits h l

def Dom {h l : ℕ} (m : ℕ) : Ix h l → Type
  | .inl _ => Fin (m^(l+1))
  | .inr _ => Fin m

instance instDomFintype {h l : ℕ} (m : ℕ) (i : Ix h l) : Fintype (Dom m i) := by
  cases i <;> exact inferInstanceAs (Fintype (Fin _))

instance instDomNonempty {h l m : ℕ} [NeZero m] (i : Ix h l) : Nonempty (Dom m i) := by
  cases i <;> exact inferInstanceAs (Nonempty (Fin _))

abbrev World (h l m : ℕ) := (i : Ix h l) → Dom m i

def row {h l m : ℕ} (w : World h l m) (r : Rows h l) : Fin (m^(l+1)) := w (.inl r)
def digit {h l m : ℕ} (w : World h l m) (p : Fin h) (j : Fin (l+1)) : Fin m := w (.inr (p,j))

def roleTime {h l : ℕ} : Rows h l → ℕ
  | .inl p => p.val*(l+1)
  | .inr (p,j) => p.val*(l+1)+j.val+1

def digitTime {h l : ℕ} (d : Digits h l) : ℕ := d.1.val*(l+1)+d.2.val

def time {h l : ℕ} : Ix h l → ℕ := Sum.elim roleTime digitTime

def visible (h l t : ℕ) : Finset (Ix h l) := univ.filter (fun i => time i < t)
def key {h l m : ℕ} (t : ℕ) (w : World h l m) := FrontFiber.key (visible h l t) w

theorem key_row {h l m t : ℕ} {w u : World h l m} (he : key t w = key t u)
    (r : Rows h l) (hr : roleTime r < t) : row w r = row u r :=
  (FrontFiber.key_eq.mp he) (.inl r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)

theorem key_digit {h l m t : ℕ} {w u : World h l m} (he : key t w = key t u)
    (p : Fin h) (j : Fin (l+1)) (hj : digitTime (p,j) < t) : digit w p j = digit u p j :=
  (FrontFiber.key_eq.mp he) (.inr (p,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

/-- At a fixed address, a new row label and an unseen string letter have
exactly the product of their two uniform probabilities, conditional on the
previously visible coordinates. This upper bound also applies to any event
which forces those two guesses. -/
theorem fixed_cell {h l m t : ℕ} (u : World h l m) (r : Rows h l) (d : Digits h l)
    (hr : t ≤ roleTime r) (hd : t ≤ digitTime d) (x : Fin (m^(l+1))) (y : Fin m)
    (hit : World h l m → Prop)
    (forces : ∀ w, hit w → row w r = x ∧ digit w d.1 d.2 = y) :
    ((univ.filter (fun w => key t w = key t u ∧ hit w)).card : ℝ) ≤
      (univ.filter (fun w => key t w = key t u)).card * (1 / (((m^(l+1):ℕ):ℝ)*m)) := by
  classical
  have hi : (Sum.inl r : Ix h l) ∉ visible h l t :=
    fun hx => (not_lt_of_ge hr) (Finset.mem_filter.mp hx).2
  have hj : (Sum.inr d : Ix h l) ∉ visible h l t :=
    fun hx => (not_lt_of_ge hd) (Finset.mem_filter.mp hx).2
  have H := FrontFiber.cell_two (Z:=Dom (h:=h) (l:=l) m) (visible h l t) u hi hj
    (by simp) x y hit (fun w _ hw => forces w hw)
  have hc : Fintype.card (Dom m (.inl r)) = m^(l+1) := by
    exact (Fintype.card_congr (Equiv.refl _ : Dom m (.inl r) ≃ Fin (m^(l+1)))).trans (Fintype.card_fin _)
  have he : Fintype.card (Dom m (.inr d)) = m := by
    exact (Fintype.card_congr (Equiv.refl _ : Dom m (.inr d) ≃ Fin m)).trans (Fintype.card_fin _)
  have hk (w : World h l m) : key t w = key t u ↔ FrontFiber.KeyEq (visible h l t) w u := FrontFiber.key_eq
  simp_rw [hk]
  rw [hc,he] at H
  convert! H using 1 <;> congr!

end
end Paper01.FrontDigit
