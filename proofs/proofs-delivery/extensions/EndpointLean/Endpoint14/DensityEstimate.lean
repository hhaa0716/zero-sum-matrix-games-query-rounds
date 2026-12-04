import Endpoint14.Density
import Endpoint14.LayoutIndices

/-! Row and column densities in a publicly paired binary layout. The
possible unpaired site of an odd order contributes a number between zero
and one to a line sum. Both endpoints below are independent of the world. -/
namespace Endpoint14.DensityEstimate

open Phase Density
open scoped Classical BigOperators

noncomputable section

def lo (n K : ℕ) : ℚ := 1/2 - ((K:ℚ)+4)/n
def hi (n K g : ℕ) : ℚ := 1/2 + 1/(2*(g:ℚ)) + ((K:ℚ)+4)/n

theorem width {n K g : ℕ} (hn : 0 < n) :
    hi n K g - lo n K ≤ 1/(2*(g:ℚ)) + 8*((K:ℚ)+8)/n := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  calc
    _ = 1/(2*(g:ℚ)) + (2*(K:ℚ)+8)/n := by unfold hi lo; ring
    _ ≤ _ := by
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith [Nat.cast_nonneg (α:=ℚ) K]

theorem of_signed_sum {n K g : ℕ} (hn : 0 < n) (f : Fin n → ℚ) (z : ℚ)
    (below : ((n/2:ℕ):ℚ) + z ≤ ∑ i, f i)
    (above : (∑ i, f i) ≤ ((n/2:ℕ):ℚ) + z + 1)
    (zlo : -((K:ℚ)+3) ≤ z) (zhi : z ≤ (n:ℚ)/(2*g)+K+3) :
    lo n K ≤ avg f ∧ avg f ≤ hi n K g := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have floorlo : (n:ℚ) ≤ 2*((n/2:ℕ):ℚ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have floorhi : 2*((n/2:ℕ):ℚ) ≤ n := by
    exact_mod_cast (show 2*(n/2) ≤ n by omega)
  simp only [avg,Fintype.card_fin,lo,hi]
  constructor
  · apply (le_div_iff₀ hn').mpr
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  · apply (div_le_iff₀ hn').mpr
    rw [add_mul,div_mul_cancel₀ _ hn'.ne',add_mul]
    have mulform : (n:ℚ)/(2*g) = (1/(2*(g:ℚ)))*n := by ring
    rw [mulform] at zhi
    linarith

theorem signed_abs {I : Type} [Fintype I] (f : I → Entry) :
    |∑ i, (f i).pay| ≤ ((Finset.univ.filter (fun i => f i ≠ .zero)).card : ℚ) := by
  calc
    _ ≤ ∑ i, |(f i).pay| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, if f i ≠ .zero then (1:ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      cases f i <;> decide
    _ = _ := Finset.sum_boole _ _

def rowClass (n K g : ℕ) (f : Fin (n/2) → Entry) : Prop :=
    (Finset.univ.filter (fun j => f j ≠ .zero)).card ≤ K ∨
    ((∀ j, f j ≠ .neg) ∧
      ((Finset.univ.filter (fun j => f j ≠ .zero)).card : ℚ) ≤ (n:ℚ)/(2*g)+1)

theorem row_bounds {n K g : ℕ} (f : Fin (n/2) → Entry) (cls : rowClass n K g f) :
    -((K:ℚ)+3) ≤ ∑ j, (f j).pay ∧ (∑ j, (f j).pay) ≤ (n:ℚ)/(2*g)+K+3 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (signed_abs f)
  have hk : 0 ≤ (K:ℚ) := by positivity
  have frac : 0 ≤ (n:ℚ)/(2*g) := by positivity
  rcases cls with small | ⟨np,bound⟩
  · have card : ((Finset.univ.filter (fun j => f j ≠ .zero)).card : ℚ) ≤ K := by
      exact_mod_cast small
    constructor <;> linarith
  · have nn : 0 ≤ ∑ j, (f j).pay := by
      apply Finset.sum_nonneg
      intro j _
      cases h : f j with
      | neg => exact False.elim (np j h)
      | zero => exact le_rfl
      | pos => exact zero_le_one
    constructor <;> linarith

theorem column_bounds {n K g : ℕ} (f : Fin (n/2) → Entry)
    (sparse : (Finset.univ.filter (fun i => f i ≠ .zero)).card ≤ 3) :
    -((K:ℚ)+3) ≤ ∑ j, (f j).pay ∧ (∑ j, (f j).pay) ≤ (n:ℚ)/(2*g)+K+3 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (signed_abs f)
  have bound : ((Finset.univ.filter (fun i => f i ≠ .zero)).card : ℚ) ≤ 3 := by
    exact_mod_cast sparse
  have hk : 0 ≤ (K:ℚ) := by positivity
  have frac : 0 ≤ (n:ℚ)/(2*g) := by positivity
  constructor <;> linarith

/-! Used inside namespace Endpoint14.DensityEstimate. -/

/-- Omitting the possible last physical coordinate loses between zero
and one unit of a binary row or column sum. The paired coordinates can
be given by any embedding, so no special enumeration is needed here. -/
theorem pair_sum_bounds {n : ℕ} (e : (Fin (n/2) × Bool) ↪ Fin n)
    (f : Fin n → ℚ) (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) :
    (∑ z : Fin (n/2) × Bool, f (e z)) ≤ ∑ i, f i ∧
    (∑ i, f i) ≤ (∑ z : Fin (n/2) × Bool, f (e z)) + 1 := by
  classical
  let S := Finset.univ.map e
  have cardS : S.card = (n/2)*2 := by simp [S]
  have remCard : Sᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin, cardS]
    omega
  have remLo : (0 : ℚ) ≤ ∑ i ∈ Sᶜ, f i := Finset.sum_nonneg (fun i _ => hn i)
  have remHi : (∑ i ∈ Sᶜ, f i) ≤ (Sᶜ.card : ℚ) := by
    simpa using (Finset.sum_le_sum (s := Sᶜ) (fun i _ => hu i))
  have remRat : (Sᶜ.card : ℚ) ≤ 1 := by exact_mod_cast remCard
  have eq := S.sum_add_sum_compl f
  have eqPair : (∑ i ∈ S, f i) = ∑ z : Fin (n/2) × Bool, f (e z) :=
    Finset.sum_map Finset.univ e f
  rw [eqPair] at eq
  constructor <;> linarith


theorem line_interval {n K g : ℕ} (hn : 0 < n)
    (e : (Fin (n/2) × Bool) ↪ Fin n) (f : Fin n → ℚ) (u : Fin (n/2) → Entry)
    (b : Bool) (bits : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (pair : ∀ j c, f (e (j,c)) = bit (u j) c b)
    (zlo : -((K:ℚ)+3) ≤ ∑ j, (u j).pay)
    (zhi : (∑ j, (u j).pay) ≤ (n:ℚ)/(2*g)+K+3) :
    lo n K ≤ avg f ∧ avg f ≤ hi n K g := by
  have paired_eq : (∑ j : Fin (n/2) × Bool, f (e j)) =
      ((n/2:ℕ):ℚ) + ∑ j, (u j).pay := by
    rw [Fintype.sum_prod_type]
    simp only [pair,sum_phases,Finset.sum_add_distrib]
    simp
  obtain ⟨lb,ub⟩ := pair_sum_bounds e f (fun i => (bits i).1) (fun i => (bits i).2)
  rw [paired_eq] at lb ub
  exact of_signed_sum hn f _ lb ub zlo zhi

/-- Direct statement on actual row and column averages. The public phase
maps may have one unpaired input, and its binary value remains unrestricted. -/
theorem full_density_interval {n K g : ℕ} (hn : 0 < n) {I J : Type}
    (B : I → J → Entry) (rows : Fin n → I × Bool) (cols : Fin n → J × Bool)
    (e : (Fin (n/2) × Bool) ↪ Fin n) (rbase : Fin (n/2) → I) (cbase : Fin (n/2) → J)
    (rpair : ∀ j b, rows (e (j,b)) = (rbase j,b))
    (cpair : ∀ j b, cols (e (j,b)) = (cbase j,b))
    (rclass : ∀ i, rowClass n K g (fun j => B i (cbase j)))
    (cclass : ∀ j, (Finset.univ.filter (fun i => B (rbase i) j ≠ .zero)).card ≤ 3) :
    (∀ i, lo n K ≤ avg (fun j => binaryBoard B (rows i) (cols j)) ∧
      avg (fun j => binaryBoard B (rows i) (cols j)) ≤ hi n K g) ∧
    (∀ j, lo n K ≤ avg (fun i => binaryBoard B (rows i) (cols j)) ∧
      avg (fun i => binaryBoard B (rows i) (cols j)) ≤ hi n K g) := by
  have bits (i j : Fin n) : 0 ≤ binaryBoard B (rows i) (cols j) ∧
      binaryBoard B (rows i) (cols j) ≤ 1 := by
    rcases binary_board_entries B (rows i) (cols j) with h|h <;> rw [h] <;> norm_num
  constructor
  · intro i
    obtain ⟨l,h⟩ := row_bounds _ (rclass (rows i).1)
    apply line_interval hn e _ _ (rows i).2 (bits i) _ l h
    intro j c
    rw [cpair]
    exact symmetric _ _ _
  · intro j
    obtain ⟨l,h⟩ := column_bounds (K:=K) (g:=g) _ (cclass (cols j).1)
    apply line_interval hn e _ _ (cols j).2 (fun i => bits i j) _ l h
    intro i c
    rw [rpair]
    rfl

/-- Specialization to the public layout's actual consecutive phase indices,
including the unpaired odd-dimensional row and column. -/
theorem paired_density_interval {n K g : ℕ} (hn : 0 < n) {I J : Type}
    (B : I → J → Entry) (rbase : Fin (n/2) → I) (cbase : Fin (n/2) → J)
    (rpad : I × Bool) (cpad : J × Bool)
    (rclass : ∀ i, rowClass n K g (fun j => B i (cbase j)))
    (cclass : ∀ j, (Finset.univ.filter (fun i => B (rbase i) j ≠ .zero)).card ≤ 3) :
    let A := fun i j : Fin n => binaryBoard B (SquareLayout.paired rbase rpad i)
      (SquareLayout.paired cbase cpad j)
    (∀ i, lo n K ≤ avg (A i) ∧ avg (A i) ≤ hi n K g) ∧
    (∀ j, lo n K ≤ avg (fun i => A i j) ∧ avg (fun i => A i j) ≤ hi n K g) :=
  full_density_interval hn B _ _ (SquareLayout.pairEmbedding n) rbase cbase
    (SquareLayout.paired_pairIndex rbase rpad) (SquareLayout.paired_pairIndex cbase cpad)
    rclass cclass

end
end Endpoint14.DensityEstimate
