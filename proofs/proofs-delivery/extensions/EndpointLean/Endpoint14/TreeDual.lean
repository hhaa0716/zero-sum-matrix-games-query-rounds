import Endpoint14.TreeWeights

/-! Column strategies for the three-entry calibration tree in Appendix I.14.
The public segment length is written `k+1`. -/
namespace Endpoint14.TreeDual

open TreeWeights
open scoped BigOperators

abbrev Internal (a : ℕ) := (d : Fin a) × Fin (2^d.val)
abbrev CoreCols (a k : ℕ) :=
  Internal a ⊕ (Fin (2^a) ⊕ (Fin (2^a) × Fin (k+2)))
abbrev CoreRows (a k : ℕ) := Row a (2^a*(k+1))

def coreColumn {a k : ℕ} : CoreCols a k → Column a (2^a*(k+1))
  | .inl ⟨d,i⟩ => .internal d i
  | .inr (.inl p) => .attach p
  | .inr (.inr (p,j)) => prefixColumn p j

def strongBoard {a k : ℕ} (r : CoreRows a k) (c : CoreCols a k) : ℚ :=
  entries (coreColumn c) r

def finalSegment (a : ℕ) : Fin (2^a) := ⟨2^a-1, by
  have : 0 < 2^a := by positivity
  omega⟩

def finalColumn (a k : ℕ) : CoreCols a k :=
  .inr (.inr (finalSegment a, Fin.last (k+1)))

def weakBoard {a k : ℕ} (r : CoreRows a k) (c : CoreCols a k) : ℚ :=
  strongBoard r c -
    if c = finalColumn a k then atom (timeRow (Fin.last (2^a*(k+1)))) r else 0

/-- This temporary extension to natural-number time indices simplifies the
telescoping identities. Only indices in the actual segment range occur. -/
def timeAtom {a k : ℕ} (r : CoreRows a k) (t : ℕ) : ℚ :=
  if h : t ≤ 2^a*(k+1) then atom (timeRow ⟨t,by omega⟩) r else 0

theorem timeAtom_fin {a k : ℕ} (r : CoreRows a k) (i : Fin (2^a*(k+1)+1)) :
    timeAtom r i.val = atom (timeRow i) r := by
  simp [timeAtom, Nat.le_of_lt_succ i.isLt]

theorem timeAtom_zero {a k : ℕ} (r : CoreRows a k) :
    timeAtom r 0 = atom (.inl (root a)) r := by simp [timeAtom, timeRow]

theorem timeAtom_final {a k : ℕ} (r : CoreRows a k) :
    timeAtom r (2^a*(k+1)) = atom (timeRow (Fin.last (2^a*(k+1)))) r :=
  timeAtom_fin r (Fin.last _)

theorem mark_transfer {a k : ℕ} (r : CoreRows a k) (p : Fin (2^a)) (j : Fin (k+2))
    (hj : j.val ≠ 0) :
    strongBoard r (.inr (.inr (p,j))) = atom (.inr (.inl p)) r -
        timeAtom r (p.val*(k+1)) + timeAtom r (p.val*(k+1)+j.val) := by
  simp only [strongBoard, coreColumn, prefixColumn, hj, if_false, entries]
  have h0 := timeAtom_fin r (segmentTime (L := k+1) p 0)
  have h1 := timeAtom_fin r (segmentTime (L := k+1) p j)
  simpa [segmentTime] using congrArg₂ (fun v w => atom (.inr (.inl p)) r - v + w)
    h0.symm h1.symm

theorem strong_row_core (a k : ℕ) :
    ∃ p : HiddenPath.Strategy (CoreRows a k), ∀ c : CoreCols a k,
      HiddenPath.payoff p (fun r => strongBoard r c) = 1 / (denominator a (2^a*(k+1)) : ℚ) := by
  obtain ⟨p,hp⟩ := strong_row_strategy a (2^a*(k+1))
  exact ⟨p, fun c => hp (coreColumn c)⟩

abbrev WeakSupport (a : ℕ) := Internal a ⊕ (Fin (2^a) ⊕ Fin (2^a))

def weakLabel {a k : ℕ} : WeakSupport a → CoreCols a k
  | .inl u => .inl u
  | .inr (.inl p) => .inr (.inl p)
  | .inr (.inr p) => .inr (.inr (p,Fin.last (k+1)))

theorem weak_card_pos (a : ℕ) : 0 < Fintype.card (WeakSupport a) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨.inr (.inr (finalSegment a))⟩

noncomputable def weakStrategy (a k : ℕ) : HiddenPath.Strategy (CoreCols a k) :=
  Weights.push (Weights.normalize (fun _ : WeakSupport a => (1 : ℚ)) (by simp)
    (Fintype.card (WeakSupport a)) (Nat.cast_pos.mpr (weak_card_pos a)) (by simp))
    (weakLabel (k := k))

theorem weak_sum_corrected {a k : ℕ} (r : CoreRows a k) :
    (∑ z : WeakSupport a, weakBoard r (weakLabel z)) =
      (∑ z : WeakSupport a, strongBoard r (weakLabel z)) - timeAtom r (2^a*(k+1)) := by
  classical
  simp only [weakBoard, Finset.sum_sub_distrib, timeAtom_final]
  congr 1
  simp [Fintype.sum_sum_type, weakLabel, finalColumn]

theorem full_transfer {a k : ℕ} (r : CoreRows a k) (p : Fin (2^a)) :
    strongBoard r (.inr (.inr (p,Fin.last (k+1)))) = atom (.inr (.inl p)) r -
      timeAtom r (p.val*(k+1)) + timeAtom r ((p.val+1)*(k+1)) := by
  rw [mark_transfer r p _ (by simp), Nat.add_mul, one_mul]
  rfl

abbrev WordSupport (k : ℕ) := Unit ⊕ (Fin k ⊕ Unit)
abbrev StrongSupport (a k : ℕ) := Internal a ⊕ (Fin (2^a) ⊕ (Fin (2^a) × WordSupport k))

def wordLength {k : ℕ} : WordSupport k → Fin (k+2)
  | .inl _ => 0
  | .inr (.inl j) => j.succ.castSucc
  | .inr (.inr _) => Fin.last (k+1)

def strongLabel {a k : ℕ} : StrongSupport a k → CoreCols a k
  | .inl u => .inl u
  | .inr (.inl p) => .inr (.inl p)
  | .inr (.inr (p,j)) => .inr (.inr (p,wordLength j))

def fullMass {a k : ℕ} (p : Fin (2^a)) : ℚ :=
  1 + (((2^a : ℕ) : ℚ) - 1 - (p.val : ℚ)) * (k+1)

def strongMass {a k : ℕ} : StrongSupport a k → ℚ
  | .inl u => (2^a*(k+1) : ℕ) + 1 + (u.1.val : ℚ)
  | .inr (.inl _) => (2^a*(k+1) : ℕ) + 1 + (a : ℚ)
  | .inr (.inr (p,.inl _)) => (a : ℚ) + 2 + (p.val : ℚ) * (k+1)
  | .inr (.inr (_,.inr (.inl _))) => 1
  | .inr (.inr (p,.inr (.inr _))) => fullMass (k := k) p

theorem strongMass_nonneg {a k : ℕ} (z : StrongSupport a k) : 0 ≤ strongMass z := by
  rcases z with u | (p | ⟨p, w⟩)
  · dsimp [strongMass]; positivity
  · dsimp [strongMass]; positivity
  rcases w with _ | (j | _)
  · dsimp [strongMass]; positivity
  · simp [strongMass]
  · have h : (p.val : ℚ) + 1 ≤ (2^a : ℕ) := by exact_mod_cast p.isLt
    have h' : 0 ≤ ((2^a : ℕ) : ℚ) - 1 - p.val := by linarith
    dsimp [strongMass, fullMass]
    positivity

def levelSum {a : ℕ} (F : Node a → ℚ) (d : Fin (a+1)) : ℚ :=
  ∑ i : Fin (2^d.val), F ⟨d,i⟩

private def pairIndex (n : ℕ) :
    Fin (2^n) × Fin 2 ≃ Fin (2^(n+1)) where
  toFun k := ⟨2*k.1.val+k.2.val, by
    have := k.1.isLt
    have := k.2.isLt
    rw [pow_succ]
    omega⟩
  invFun j := (⟨j.val / 2, by have := j.isLt; have := pow_succ 2 n; omega⟩,
    ⟨j.val % 2, by omega⟩)
  left_inv := by
    intro k
    apply Prod.ext <;> apply Fin.ext <;>
      have := k.2.isLt <;> simp <;> omega
  right_inv := by intro j; apply Fin.ext; simp; omega

theorem children_sum {a : ℕ} (F : Node a → ℚ) (d : Fin a) :
    (∑ i : Fin (2^d.val), (F (child d i false) + F (child d i true))) =
      levelSum F d.succ := by
  calc
    _ = ∑ k : Fin (2^d.val) × Fin 2, F ⟨d.succ,pairIndex d.val k⟩ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      rfl
    _ = _ := (pairIndex d.val).sum_comp (fun j => F (⟨d.succ,j⟩ : Node a))

theorem level_difference {a : ℕ} (F : Node a → ℚ) (d : Fin a) :
    (∑ i : Fin (2^d.val), (F (parent d i) - F (child d i false) -
        F (child d i true))) = levelSum F d.castSucc - levelSum F d.succ := by
  rw [← children_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib]
  change _ = (∑ i, F (parent d i)) - _
  ring

theorem fin_telescope {n : ℕ} (S : Fin (n+1) → ℚ) :
    (∑ d : Fin n, (S d.castSucc - S d.succ)) = S 0 - S (Fin.last n) := by
  have h : (∑ d : Fin n, S d.castSucc) + S (Fin.last n) =
      S 0 + ∑ d : Fin n, S d.succ := by
    rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
  rw [Finset.sum_sub_distrib]
  linarith

private theorem level_zero {a : ℕ} (F : Node a → ℚ) : levelSum F 0 = F (root a) := by
  exact Fin.sum_univ_one _

theorem weak_tree_flux {a : ℕ} (F : Node a → ℚ) :
    (∑ d : Fin a, ∑ i : Fin (2^d.val), (F (parent d i) - F (child d i false) -
        F (child d i true))) + (∑ p, F (leaf p)) = F (root a) := by
  simp_rw [level_difference]
  rw [fin_telescope, level_zero]
  change _ - levelSum F (Fin.last a) + levelSum F (Fin.last a) = _
  ring

theorem strong_tree_flux {a : ℕ} (C : ℚ) (F : Node a → ℚ) :
    (∑ d : Fin a, ∑ i : Fin (2^d.val), (C + d.val) *
       (F (parent d i) - F (child d i false) - F (child d i true))) +
      (C + a) * (∑ p, F (leaf p)) = (C - 1) * F (root a) + ∑ v, F v := by
  simp_rw [← Finset.mul_sum, level_difference]
  let G (d : Fin (a+1)) := (C + d.val) * levelSum F d
  have e (d : Fin a) : (C + d.val) * (levelSum F d.castSucc - levelSum F d.succ) =
      (G d.castSucc - G d.succ) + levelSum F d.succ := by
    simp [G, Fin.val_succ]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, fin_telescope]
  have allLevels : (∑ v : Node a, F v) = levelSum F 0 + ∑ d : Fin a, levelSum F d.succ := by
    rw [Fintype.sum_sigma]
    exact Fin.sum_univ_succ _
  rw [allLevels, ← level_zero F]
  change G 0 - G (Fin.last a) + _ + (C + a) * levelSum F (Fin.last a) = _
  simp [G]
  ring

/-- Removing the final positive entry of the last full word leaves only
the charge at the root after summing one full word from each segment. -/
theorem weak_segment_flux (h L : ℕ) (x : ℕ → ℚ) :
    (∑ p ∈ Finset.range h, (x ((p+1)*L) - x (p*L))) - x (h*L) = -x 0 := by
  have ht := Finset.sum_range_sub (fun p => x (p*L)) h
  simp only [Nat.zero_mul] at ht
  rw [ht]
  ring

/-- The positive partial-prefix columns in each segment and the weighted
full word produce one unit at each nonroot time and remove T at the root. -/
theorem strong_segment_flux (h ell : ℕ) (x : ℕ → ℚ) :
    (∑ p ∈ Finset.range h,
      ((∑ j ∈ Finset.range ell, (x (p*(ell+1)+j+1) - x (p*(ell+1)))) +
       (1 + ((h:ℚ)-1-p)*(ell+1)) * (x ((p+1)*(ell+1)) - x (p*(ell+1))))) =
    (∑ t ∈ Finset.range (h*(ell+1)), x (t+1)) - (h:ℚ)*(ell+1)*x 0 := by
  let V (p : ℕ) := ((h : ℚ) - p)*(ell+1)*x (p*(ell+1))
  have segment (p : ℕ) :
      ((∑ j ∈ Finset.range ell, (x (p*(ell+1)+j+1) - x (p*(ell+1)))) +
       (1 + ((h:ℚ)-1-p)*(ell+1)) * (x ((p+1)*(ell+1)) - x (p*(ell+1)))) =
       (∑ j ∈ Finset.range (ell+1), x (p*(ell+1)+j+1)) + (V (p+1) - V p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, V, Nat.cast_add,
      Nat.cast_one, Nat.succ_mul]
    rw [show p*(ell+1)+ell+1 = p*(ell+1)+(ell+1) by omega]
    ring
  have blocks (n : ℕ) :
      (∑ p ∈ Finset.range n, ∑ j ∈ Finset.range (ell+1), x (p*(ell+1)+j+1)) =
      ∑ t ∈ Finset.range (n*(ell+1)), x (t+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul]
      symm
      exact Finset.sum_range_add (fun t => x (t+1)) _ _
  simp_rw [segment]
  rw [Finset.sum_add_distrib, blocks, Finset.sum_range_sub V]
  simp [V, sub_eq_add_neg]

theorem weak_fin_flux (h L : ℕ) (x : ℕ → ℚ) :
    (∑ p : Fin h, (x ((p.val+1)*L) - x (p.val*L))) - x (h*L) = -x 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun p => x ((p+1)*L) - x (p*L))]
  exact weak_segment_flux h L x

theorem strong_fin_flux (h ell : ℕ) (x : ℕ → ℚ) :
    (∑ p : Fin h,
      ((∑ j : Fin ell, (x (p.val*(ell+1)+j.val+1) - x (p.val*(ell+1)))) +
       (1 + ((h:ℚ)-1-p.val)*(ell+1)) * (x ((p.val+1)*(ell+1)) - x (p.val*(ell+1))))) =
    (∑ t : Fin (h*(ell+1)), x (t.val+1)) - (h:ℚ)*(ell+1)*x 0 := by
  have inner (p : Fin h) :
      (∑ j : Fin ell, (x (p.val*(ell+1)+j.val+1) - x (p.val*(ell+1)))) =
      ∑ j ∈ Finset.range ell, (x (p.val*(ell+1)+j+1) - x (p.val*(ell+1))) :=
    Fin.sum_univ_eq_sum_range (fun j => x (p.val*(ell+1)+j+1) - x (p.val*(ell+1))) ell
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range (fun p =>
    (∑ j ∈ Finset.range ell, (x (p*(ell+1)+j+1) - x (p*(ell+1)))) +
    (1 + ((h:ℚ)-1-p)*(ell+1)) * (x ((p+1)*(ell+1)) - x (p*(ell+1))))]
  rw [Fin.sum_univ_eq_sum_range (fun t => x (t+1))]
  exact strong_segment_flux h ell x

theorem internal_entry {a k : ℕ} (r : CoreRows a k) (u : Internal a) :
    strongBoard r (.inl u) = atom (.inl (parent u.1 u.2)) r -
      atom (.inl (child u.1 u.2 false)) r - atom (.inl (child u.1 u.2 true)) r := rfl

theorem attach_entry {a k : ℕ} (r : CoreRows a k) (p : Fin (2^a)) :
    strongBoard r (.inr (.inl p)) = atom (.inl (leaf p)) r - atom (.inr (.inl p)) r := rfl

theorem weak_unit_sum {a k : ℕ} (r : CoreRows a k) :
    (∑ z : WeakSupport a, weakBoard r (weakLabel z)) = 0 := by
  let F : Node a → ℚ := fun v => atom (.inl v) r
  let G : Fin (2^a) → ℚ := fun p => atom (.inr (.inl p)) r
  let x := timeAtom r
  have ht := weak_tree_flux F
  have hs := weak_fin_flux (2^a) (k+1) x
  have h0 : x 0 = F (root a) := timeAtom_zero r
  have parts (p : Fin (2^a)) : G p - x (p.val*(k+1)) + x ((p.val+1)*(k+1)) =
      G p + (x ((p.val+1)*(k+1)) - x (p.val*(k+1))) := by ring
  rw [weak_sum_corrected]
  simp only [Fintype.sum_sum_type, weakLabel, Fintype.sum_sigma,
    full_transfer, internal_entry, attach_entry]
  change (∑ d : Fin a, ∑ i : Fin (2^d.val), (F (parent d i) - F (child d i false) -
    F (child d i true))) + ((∑ p, (F (leaf p) - G p)) +
    ∑ p, (G p - x (p.val*(k+1)) + x ((p.val+1)*(k+1)))) - x (2^a*(k+1)) = 0
  simp_rw [parts]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at ht hs ⊢
  linarith

theorem weak_zero_payoff {a k : ℕ} (r : CoreRows a k) :
    HiddenPath.payoff (weakStrategy a k) (weakBoard r) = 0 := by
  rw [weakStrategy, Weights.payoff_push, Weights.payoff_normalize]
  simp only [one_mul, weak_unit_sum, zero_div]

theorem row_atom_partition {a k : ℕ} (r : CoreRows a k) :
    (∑ v : Node a, atom (.inl v) r) + (∑ p : Fin (2^a), atom (.inr (.inl p)) r) +
    (∑ t : Fin (2^a*(k+1)), timeAtom r (t.val+1)) = 1 := by
  classical
  have h (t : Fin (2^a*(k+1))) :
      timeAtom r (t.val+1) = atom (.inr (.inr t)) r := by
    simpa [timeRow] using timeAtom_fin r t.succ
  have all : (∑ s : CoreRows a k, atom s r) = 1 := by simp [atom]
  simpa only [h, Fintype.sum_sum_type, add_assoc] using all

theorem strong_word_sum {a k : ℕ} (r : CoreRows a k) (p : Fin (2^a)) :
    (∑ w : WordSupport k, strongMass (.inr (.inr (p,w))) *
      strongBoard r (strongLabel (.inr (.inr (p,w))))) =
    (((2^a*(k+1) : ℕ) : ℚ) + a + 2) * atom (.inr (.inl p)) r +
      (∑ j : Fin k, (timeAtom r (p.val*(k+1)+j.val+1) - timeAtom r (p.val*(k+1)))) +
      fullMass (k := k) p *
        (timeAtom r ((p.val+1)*(k+1)) - timeAtom r (p.val*(k+1))) := by
  have hmid (j : Fin k) : strongBoard r (.inr (.inr (p,j.succ.castSucc))) =
      atom (.inr (.inl p)) r +
      (timeAtom r (p.val*(k+1) + j.val + 1) - timeAtom r (p.val*(k+1))) := by
    rw [mark_transfer r p _ (by simp)]
    simp only [Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc]
    ring
  have hzero : strongBoard r (.inr (.inr (p,0))) = atom (.inr (.inl p)) r := by
    simp [strongBoard, coreColumn, prefixColumn, entries]
  simp only [Fintype.sum_sum_type, strongMass, strongLabel, wordLength,
    one_mul, hzero, full_transfer, hmid, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul,
    Nat.cast_one, one_mul]
  generalize (∑ j : Fin k, (timeAtom r (p.val*(k+1)+j.val+1) - timeAtom r (p.val*(k+1)))) = partialSum
  unfold fullMass
  push_cast
  ring

theorem strong_unit_rows {a k : ℕ} (r : CoreRows a k) :
    (∑ z : StrongSupport a k, strongMass z * strongBoard r (strongLabel z)) = 1 := by
  let B : ℚ := (2^a*(k+1) : ℕ)
  let F : Node a → ℚ := fun v => atom (.inl v) r
  let G : Fin (2^a) → ℚ := fun p => atom (.inr (.inl p)) r
  let x := timeAtom r
  let flux (p : Fin (2^a)) :=
    (∑ j : Fin k, (x (p.val*(k+1)+j.val+1) - x (p.val*(k+1)))) +
       fullMass (k := k) p * (x ((p.val+1)*(k+1)) - x (p.val*(k+1)))
  have ht := strong_tree_flux (B+1) F
  have hs : (∑ p, flux p) = (∑ t : Fin (2^a*(k+1)), x (t.val+1)) - B*x 0 := by
    simpa only [flux, fullMass, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      strong_fin_flux (2^a) k x
  have hw (p : Fin (2^a)) :
      (∑ w : WordSupport k, strongMass (.inr (.inr (p,w))) *
        strongBoard r (strongLabel (.inr (.inr (p,w))))) = (B+a+2)*G p + flux p := by
    simpa only [B,G,flux,x,add_assoc] using strong_word_sum r p
  have h0 : x 0 = F (root a) := timeAtom_zero r
  have hp : (∑ v, F v) + (∑ p, G p) + (∑ t : Fin (2^a*(k+1)), x (t.val+1)) = 1 :=
    row_atom_partition r
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp_rw [hw]
  change (∑ d : Fin a, ∑ i : Fin (2^d.val), (B+1+d.val) *
    (F (parent d i) - F (child d i false) - F (child d i true))) +
    ((∑ p, (B+1+a)*(F (leaf p)-G p)) +
       ∑ p, ((B+a+2)*G p + flux p)) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hs, h0]
  linear_combination ht + hp

theorem timeRow_injective {a T : ℕ} : Function.Injective (timeRow (a:=a) (T:=T)) := by
  let index : Row a T → Fin (T+1) := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Fin.succ)
  have inv (t : Fin (T+1)) : index (timeRow t) = t := by
    refine Fin.cases ?_ (fun s => ?_) t <;> simp [index, timeRow]
  intro s t e
  simpa only [inv] using congrArg index e

theorem last_node_atom {a T : ℕ} (hT : 0 < T) (v : Node a) :
    atom (.inl v) (timeRow (Fin.last T)) = 0 := by
  cases T with
  | zero => omega
  | succ T =>
    have e : Fin.last (T+1) = (Fin.last T).succ := by apply Fin.ext; rfl
    rw [e]
    simp only [atom, timeRow, Fin.cases_succ, reduceCtorEq, if_false]

theorem last_marker_atom {a T : ℕ} (p : Fin (2^a)) :
    atom (.inr (.inl p)) (timeRow (Fin.last T)) = 0 := by
  exact if_neg (Ne.symm (marker_ne_time p _))

theorem segmentTime_last_iff {a L : ℕ} (hL : 0 < L) (p : Fin (2^a))
    (j : Fin (L+1)) :
    segmentTime p j = Fin.last (2^a*L) ↔ p.val+1 = 2^a ∧ j.val = L := by
  have hp := p.isLt
  have hj := j.isLt
  constructor
  · intro eq
    have ee := congrArg Fin.val eq
    change p.val * L + j.val = 2^a * L at ee
    have ep : p.val+1 = 2^a := by
      by_contra hn
      have hlt : p.val + 1 < 2^a := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hlt hL
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have epL := congrArg (fun n : ℕ => n*L) ep
    change (p.val+1)*L = 2^a*L at epL
    rw [Nat.add_mul, one_mul] at epL
    exact ⟨ep, by omega⟩
  · rintro ⟨hp',hj'⟩
    apply Fin.ext
    change p.val*L + j.val = 2^a*L
    calc
      _ = (p.val+1)*L := by rw [hj', Nat.add_mul, one_mul]
      _ = _ := congrArg (fun n : ℕ => n*L) hp'

theorem last_segment_atom {a L : ℕ} (hL : 0 < L) (p : Fin (2^a)) (j : Fin (L+1)) :
    atom (timeRow (a:=a) (segmentTime p j)) (timeRow (Fin.last (2^a*L))) =
      if p.val+1 = 2^a ∧ j.val = L then 1 else 0 := by
  by_cases h : p.val+1 = 2^a ∧ j.val = L
  · rw [if_pos h, (segmentTime_last_iff hL p j).2 h]
    simp [atom]
  · rw [if_neg h]
    exact if_neg (fun eq => h ((segmentTime_last_iff hL p j).1 (timeRow_injective eq.symm)))

/-- On the final secret row, only the strong terminal full-prefix column has payoff one. -/
theorem last_prefix_entry {a L : ℕ} (hL : 0 < L) (p : Fin (2^a)) (j : Fin (L+1)) :
    entries (prefixColumn p j) (timeRow (Fin.last (2^a*L))) =
      if p.val+1 = 2^a ∧ j.val = L then 1 else 0 := by
  by_cases hj : j.val = 0
  · simp [prefixColumn, hj, Ne.symm hL.ne', entries, last_marker_atom]
  · simp [prefixColumn, hj, entries, last_marker_atom, last_segment_atom hL,
      Ne.symm hL.ne']

theorem weak_last_zero {a k : ℕ} (c : CoreCols a k) :
    weakBoard (timeRow (Fin.last (2^a*(k+1)))) c = 0 := by
  have hT : 0 < 2^a*(k+1) := by positivity
  rcases c with ⟨d,i⟩ | p | ⟨p,j⟩
  · simp [weakBoard, strongBoard, coreColumn, finalColumn, entries, last_node_atom hT]
  · simp [weakBoard, strongBoard, coreColumn, finalColumn, entries, last_node_atom hT,
      last_marker_atom]
  · have ip : p = finalSegment a ↔ p.val + 1 = 2^a := by
      rw [Fin.ext_iff]
      change p.val = 2^a-1 ↔ _
      have hpow : 0 < 2^a := by positivity
      omega
    have ij : j = Fin.last (k+1) ↔ j.val = k+1 := Fin.ext_iff
    simp [weakBoard, strongBoard, coreColumn, finalColumn, last_prefix_entry (Nat.succ_pos k),
      ip, ij, atom]

/-- Double-counting total payoff identifies the integer mass needed for
the column strategy with the already-computed row denominator. -/
theorem strong_mass_total_of_unit_rows (a k : ℕ)
    (h : ∀ r : CoreRows a k, (∑ z : StrongSupport a k,
      strongMass z * strongBoard r (strongLabel z)) = 1) :
    (∑ z : StrongSupport a k, strongMass z) = (denominator a (2^a*(k+1)) : ℚ) := by
  have hc (z : StrongSupport a k) :
      (∑ r : CoreRows a k, (rowWeight r : ℚ) * strongBoard r (strongLabel z)) = 1 :=
    unit_column_payoff (coreColumn (strongLabel z))
  calc
    _ = ∑ z : StrongSupport a k, strongMass z *
        ∑ r : CoreRows a k, (rowWeight r : ℚ) * strongBoard r (strongLabel z) := by
      simp_rw [hc, mul_one]
    _ = ∑ r : CoreRows a k, (rowWeight r : ℚ) *
        ∑ z : StrongSupport a k, strongMass z * strongBoard r (strongLabel z) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp_rw [h, mul_one]
      exact_mod_cast row_total a (2^a*(k+1))

theorem strong_value_of_unit_rows (a k : ℕ)
    (h : ∀ r : CoreRows a k, (∑ z : StrongSupport a k,
      strongMass z * strongBoard r (strongLabel z)) = 1) :
    HiddenPath.HasValue (strongBoard (a := a) (k := k)) (1/(denominator a (2^a*(k+1)) : ℚ)) := by
  have hp : (0 : ℚ) < denominator a (2^a*(k+1)) := by unfold denominator; positivity
  let q := Weights.normalize strongMass strongMass_nonneg _ hp
    (strong_mass_total_of_unit_rows a k h)
  obtain ⟨p,hr⟩ := strong_row_core a k
  refine ⟨p,Weights.push q strongLabel,fun c => (hr c).ge,?_⟩
  intro r
  rw [Weights.payoff_push]
  dsimp only [q]
  rw [Weights.payoff_normalize, h]

/-- The two saddle values on every tree and every positive segment length. -/
theorem core_values (a k : ℕ) :
    HiddenPath.HasValue (weakBoard (a := a) (k := k)) 0 ∧
    HiddenPath.HasValue (strongBoard (a := a) (k := k)) (1/(denominator a (2^a*(k+1)) : ℚ)) := by
  constructor
  · refine ⟨HiddenPath.point (timeRow (Fin.last (2^a*(k+1)))), weakStrategy a k, ?_, ?_⟩
    · intro c
      rw [HiddenPath.payoff_point, weak_last_zero]
    · exact fun r => (weak_zero_payoff r).le
  · exact strong_value_of_unit_rows a k strong_unit_rows

/-- Realizing every attainable prefix class by a public candidate word and
placing the core rows at their hidden addresses preserves both values. -/
theorem placed_dictionary_core_values {a k m : ℕ} {U : Type} [Fintype U]
    (hm : 2 ≤ m) (secret : Fin (2^a) → WordFamily.Word (k+1) m)
    (place : CoreRows a k ↪ U) :
    HiddenPath.HasValue (placeRows place (fun r c => weakBoard r (compressColumns secret c))) 0 ∧
    HiddenPath.HasValue (placeRows place (fun r c => strongBoard r (compressColumns secret c)))
      (1/(denominator a (2^a*(k+1)) : ℚ)) := by
  obtain ⟨hw,hs⟩ := core_values a k
  exact ⟨placed_dictionary_value hm secret place _ le_rfl hw,
    placed_dictionary_value hm secret place _ (by positivity) hs⟩

end Endpoint14.TreeDual
