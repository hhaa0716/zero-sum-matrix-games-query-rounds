import Endpoint14.PhysicalValues

/-! Public square realization of the calibrated tree. Numbering is arbitrary
and fixed before the world is sampled. Multiplicities, the phase pair of each
logical action, and the exceptional position of an odd board are explicit. -/
namespace Endpoint14.SquareLayout

open PhysicalTree TreeWeights AddressBridge
open scoped BigOperators Classical

noncomputable section

def balance (D g : ℕ) (u : Fin g) : ℕ :=
  D / g + if u.val < D % g then 1 else 0

theorem balance_sum (D g : ℕ) (hg : 0 < g) :
    (∑ u : Fin g, balance D g u) = D := by
  have hr := Nat.mod_lt D hg
  have hf : (Finset.range g).filter (fun u => u < D % g) = Finset.range (D % g) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hu => ⟨hu.trans hr, hu⟩⟩
  have count : (∑ u : Fin g, if u.val < D % g then (1 : ℕ) else 0) = D % g := by
    rw [Fin.sum_univ_eq_sum_range (fun u => if u < D % g then (1 : ℕ) else 0) g]
    rw [Finset.sum_boole, hf, Finset.card_range]
    simp
  calc
    _ = (∑ _u : Fin g, D / g) + ∑ u : Fin g, if u.val < D % g then (1 : ℕ) else 0 := by
      simp only [balance, Finset.sum_add_distrib]
    _ = g * (D / g) + D % g := by rw [count]; simp
    _ = D := Nat.div_add_mod D g

theorem balance_le_ceil (D g : ℕ) (u : Fin g) :
    balance D g u ≤ (D + g - 1) / g := by
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hdecomp := Nat.div_add_mod D g
  apply (Nat.le_div_iff_mul_le hg).2
  by_cases h : u.val < D % g
  · rw [balance, if_pos h, Nat.add_mul, Nat.one_mul, Nat.mul_comm (D/g) g]
    omega
  · rw [balance, if_neg h, Nat.add_zero, Nat.mul_comm (D/g) g]
    omega

theorem balance_pos {D g : ℕ} (hd : g ≤ D) (u : Fin g) : 0 < balance D g u := by
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hq := Nat.div_pos hd hg
  unfold balance
  omega



abbrev RowSlots (A : Type) [Fintype A] (N : ℕ) := A ⊕ Fin (N-Fintype.card A)
abbrev ColSlots (B : Type) [Fintype B] (g N : ℕ) :=
  B ⊕ ((u : Fin g) × Fin (balance (N-Fintype.card B) g u))

def rows {A : Type} [Fintype A] {N : ℕ} (fit : Fintype.card A ≤ N) :
    Fin N ≃ RowSlots A N :=
  (Fintype.equivFinOfCardEq (α:=RowSlots A N) (by
    simp only [RowSlots,Fintype.card_sum,Fintype.card_fin]
    omega)).symm

def cols {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) : Fin N ≃ ColSlots B g N :=
  (Fintype.equivFinOfCardEq (α:=ColSlots B g N) (by
    simp only [ColSlots,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,balance_sum _ _ hg]
    omega)).symm

def logicalRow {A : Type} [Fintype A] {N : ℕ} (pad : A) (fit : Fintype.card A ≤ N)
    (i : Fin N) : A := Sum.elim id (fun _ => pad) (rows fit i)

def forgetCopies {B : Type} [Fintype B] {g N : ℕ} : ColSlots B g N → B ⊕ Fin g
  | .inl c => .inl c
  | .inr ⟨u,_⟩ => .inr u

def logicalCol {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) (i : Fin N) : B ⊕ Fin g :=
  forgetCopies (cols hg fit i)

theorem logicalRow_surjective {A : Type} [Fintype A] {N : ℕ} (pad : A)
    (fit : Fintype.card A ≤ N) : Function.Surjective (logicalRow pad fit) := by
  intro r
  refine ⟨(rows fit).symm (.inl r),?_⟩
  simp [logicalRow]

theorem row_extra_is_pad {A : Type} [Fintype A] {N : ℕ} (pad : A)
    (fit : Fintype.card A ≤ N) (extra : Fin (N-Fintype.card A)) :
    logicalRow pad fit ((rows fit).symm (.inr extra)) = pad := by simp [logicalRow]

theorem nonpad_row_unique {A : Type} [Fintype A] {N : ℕ} (pad : A)
    (fit : Fintype.card A ≤ N) (r : A) (ne : pad ≠ r) :
    ∃! i, logicalRow pad fit i = r := by
  refine ⟨(rows fit).symm (.inl r),by simp [logicalRow],?_⟩
  intro i hi
  apply (rows fit).injective
  rw [Equiv.apply_symm_apply]
  cases h : rows fit i with
  | inl z =>
    have zr : z = r := by simpa [logicalRow,h] using hi
    rw [zr]
  | inr z => exact False.elim (ne (by simpa [logicalRow,h] using hi))

theorem logicalCol_surjective {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) : Function.Surjective (logicalCol hg fit) := by
  intro c
  rcases c with c | u
  · refine ⟨(cols hg fit).symm (.inl c),?_⟩
    simp [logicalCol,forgetCopies]
  · have positive := balance_pos (D:=N-Fintype.card B) (g:=g) (by omega) u
    refine ⟨(cols hg fit).symm (.inr ⟨u,⟨0,positive⟩⟩),?_⟩
    simp [logicalCol,forgetCopies]

/-- The fiber over a unit is exactly the corresponding summand in the
balanced enumeration; this includes its original copy. -/
def unitFiber {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) (u : Fin g) :
    Fin (balance (N-Fintype.card B) g u) ≃ {i : Fin N // logicalCol hg fit i = .inr u} :=
  Equiv.ofBijective
    (fun z => ⟨(cols hg fit).symm (.inr ⟨u,z⟩),by simp [logicalCol,forgetCopies]⟩) (by
      constructor
      · intro x y h
        have h' := congrArg (fun v : {i : Fin N // logicalCol hg fit i = .inr u} =>
          cols hg fit v.val) h
        simpa using h'
      · rintro ⟨i,hi⟩
        have eq : forgetCopies (cols hg fit i) = .inr u := hi
        cases h : cols hg fit i with
        | inl c => simp [h,forgetCopies] at eq
        | inr v =>
          obtain ⟨v,z⟩ := v
          have vu : v = u := by simpa [h,forgetCopies] using eq
          subst v
          refine ⟨z,Subtype.ext ?_⟩
          exact (cols hg fit).symm_apply_eq.mpr h.symm)

theorem unit_fiber_card {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) (u : Fin g) :
    Fintype.card {i : Fin N // logicalCol hg fit i = .inr u} = balance (N-Fintype.card B) g u :=
  (Fintype.card_congr (unitFiber hg fit u)).symm.trans (Fintype.card_fin _)

theorem unit_fiber_le_ceil {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) (u : Fin g) :
    Fintype.card {i : Fin N // logicalCol hg fit i = .inr u} ≤ (N-Fintype.card B+g-1)/g := by
  rw [unit_fiber_card]
  exact balance_le_ceil _ _ _

theorem core_fiber_unique {B : Type} [Fintype B] {g N : ℕ} (hg : 0 < g)
    (fit : Fintype.card B + g ≤ N) (c : B) :
    ∃! i, logicalCol hg fit i = .inl c := by
  refine ⟨(cols hg fit).symm (.inl c),by simp [logicalCol,forgetCopies],?_⟩
  intro i hi
  change forgetCopies (cols hg fit i) = .inl c at hi
  apply (cols hg fit).injective
  rw [Equiv.apply_symm_apply]
  cases h : cols hg fit i with
  | inl b => simpa [h,forgetCopies] using hi
  | inr v => simp [h,forgetCopies] at hi

/-! Physical indices 2j and 2j+1 carry the two phases of logical index j.
An unpaired final index, when present, carries the public padding action. -/

def pairIndex {n : ℕ} (j : Fin (n/2)) (b : Bool) : Fin n :=
  ⟨2*j.val+b.toNat, by
    have hj := j.isLt
    cases b with
    | false => change 2*j.val+0 < n; omega
    | true => change 2*j.val+1 < n; omega⟩

def paired {A : Type*} {n : ℕ} (f : Fin (n/2) → A) (pad : A × Bool)
    (i : Fin n) : A × Bool :=
  if h : i.val / 2 < n/2 then
    (f ⟨i.val / 2,h⟩, decide (i.val % 2 = 1))
  else pad

theorem paired_pairIndex {A : Type*} {n : ℕ} (f : Fin (n/2) → A)
    (pad : A × Bool) (j : Fin (n/2)) (b : Bool) :
    paired f pad (pairIndex j b) = (f j,b) := by
  have div_index : (pairIndex j b).val / 2 = j.val := by
    change (2*j.val+b.toNat)/2 = j.val
    cases b with
    | false => change (2*j.val+0)/2 = j.val; omega
    | true => change (2*j.val+1)/2 = j.val; omega
  have mod_index : (pairIndex j b).val % 2 = b.toNat := by
    change (2*j.val+b.toNat)%2 = b.toNat
    cases b with
    | false => change (2*j.val+0)%2 = 0; omega
    | true => change (2*j.val+1)%2 = 1; omega
  have hi : (pairIndex j b).val / 2 < n/2 := div_index.trans_lt j.isLt
  unfold paired
  rw [dif_pos hi]
  apply Prod.ext
  · exact congrArg f (Fin.ext div_index)
  · change decide ((pairIndex j b).val % 2 = 1) = b
    rw [mod_index]
    cases b <;> decide

theorem paired_surjective {A : Type*} {n : ℕ}
    (f : Fin (n/2) → A) (pad : A × Bool) (hf : Function.Surjective f) :
    Function.Surjective (paired f pad) := by
  rintro ⟨u,b⟩
  obtain ⟨j,rfl⟩ := hf u
  exact ⟨pairIndex j b, paired_pairIndex f pad j b⟩

theorem paired_unpaired {A : Type*} {n : ℕ} (f : Fin (n/2) → A)
    (pad : A × Bool) (i : Fin n) (hu : n/2 ≤ i.val/2) :
    paired f pad i = pad := dif_neg (Nat.not_lt_of_ge hu)

theorem unpaired_iff_last {n : ℕ} (i : Fin n) :
    n/2 ≤ i.val/2 ↔ n % 2 = 1 ∧ i.val+1 = n := by
  have hi := i.isLt
  omega

theorem paired_odd_last {A : Type*} {n : ℕ} (f : Fin (n/2) → A)
    (pad : A × Bool) (i : Fin n) (odd : n % 2 = 1) (last : i.val+1 = n) :
    paired f pad i = pad :=
  paired_unpaired f pad i ((unpaired_iff_last i).mpr ⟨odd,last⟩)


abbrev RowBase (a k R g : ℕ) := Option (CoreRow a k R) ⊕ Fin g

theorem layout_rows_card (a k R g : ℕ) :
    Fintype.card (RowBase a k R g) = 3*2^a + (2^a*(k+1))*R + g := by
  have h := internal_count (a+1)
  change Fintype.card (Node a)+1 = 2^(a+1) at h
  rw [pow_succ] at h
  change Fintype.card (Option (Node a ⊕ (Fin (2^a) ⊕ (Fin (2^a*(k+1)) × Fin R))) ⊕ Fin g) = _
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  omega

theorem layout_cols_card (a k m : ℕ) :
    Fintype.card (CoreCol a k m) = 2^a*m^(k+1) + 2*2^a - 1 := by
  have card := dictionary_card a (k+1) m
  change Fintype.card (CoreCol a k m) + 1 = _ at card
  omega

def rowMap {a k R g n : ℕ} (fit : Fintype.card (RowBase a k R g) ≤ n/2) :
    Fin n → RowBase a k R g × Bool :=
  paired (logicalRow (.inl none) fit) (.inl none,false)

def colMap {a k m g n : ℕ} (hg : 0 < g) (fit : Fintype.card (CoreCol a k m)+g ≤ n/2) :
    Fin n → (CoreCol a k m ⊕ Fin g) × Bool :=
  paired (logicalCol hg fit) (.inr ⟨0,hg⟩,false)

theorem rowMap_surjective {a k R g n : ℕ} (fit : Fintype.card (RowBase a k R g) ≤ n/2) :
    Function.Surjective (rowMap fit) :=
  paired_surjective _ _ (logicalRow_surjective _ fit)

theorem colMap_surjective {a k m g n : ℕ}
    (hg : 0 < g) (fit : Fintype.card (CoreCol a k m)+g ≤ n/2) :
    Function.Surjective (colMap hg fit) :=
  paired_surjective _ _ (logicalCol_surjective hg fit)

/-- Both saddle certificates on the actual square `Fin n` board, including
an odd last address and every public copy of a calibration column. -/
theorem square_values {a k R m g n : ℕ} (hm : 2 ≤ m) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ n/2)
    (cf : Fintype.card (CoreCol a k m)+g ≤ n/2) (w : PrefixCount.World a k R m) :
    HiddenPath.HasValue (fun i j => physical w false g (rowMap rf i) (colMap hg cf j)) (1/2) ∧
    HiddenPath.HasValue (fun i j => physical w true g (rowMap rf i) (colMap hg cf j))
      (1/2 + 1/(2*((denominator a (2^a*(k+1)) : ℚ)+g))) := by
  obtain ⟨weak,strong⟩ := physical_values hm w g
  exact ⟨surjective_value _ _ _ (rowMap_surjective rf) (colMap_surjective hg cf) weak,
    surjective_value _ _ _ (rowMap_surjective rf) (colMap_surjective hg cf) strong⟩

end
end Endpoint14.SquareLayout
