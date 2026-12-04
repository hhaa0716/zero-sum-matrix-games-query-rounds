import Endpoint14.Weights
import Endpoint14.WordFamily

/-! The strong row certificate of the binary calibration tree in I.14.
    Heights are measured upwards from leaves. -/
namespace Endpoint14.TreeWeights

open scoped BigOperators

/-- Integer weight of a vertex with a complete subtree of height `b`. -/
def nodeWeight (b : ℕ) : ℕ := 3 * 2^b - 1

@[simp] theorem leaf_weight : nodeWeight 0 = 2 := by decide

theorem nodeWeight_succ (b : ℕ) :
    nodeWeight (b+1) = 2 * nodeWeight b + 1 := by
  have h : 0 < 2^b := by positivity
  unfold nodeWeight
  rw [pow_succ]
  omega

/-- At depth `d` there are `2^d` distinct vertices. -/
def treeTotal (a : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (a+1), 2^d * nodeWeight (a-d)

theorem treeTotal_succ (a : ℕ) :
    treeTotal (a+1) = nodeWeight (a+1) + 2 * treeTotal a := by
  unfold treeTotal
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem treeTotal_closed (a : ℕ) :
    treeTotal a = (3*a+1) * 2^a + 1 := by
  induction a with
  | zero => simp [treeTotal]
  | succ a ih =>
    have hp : 0 < 2^a := by positivity
    have hn : nodeWeight (a+1) + 1 = 3 * (2^a * 2) := by
      unfold nodeWeight
      rw [pow_succ]
      omega
    rw [treeTotal_succ, ih, pow_succ]
    nlinarith only [hn]

/-- `h` marked rows of weight one and `T` non-root secret rows of root
weight supplement the tree vertices. The root itself is counted only once. -/
theorem total_row_weight (a T : ℕ) :
    treeTotal a + 2^a + T * nodeWeight a =
      (3*2^a-1)*T + (3*a+2)*2^a + 1 := by
  rw [treeTotal_closed]
  unfold nodeWeight
  ring

/-- A vertex is identified by its depth and its horizontal index. -/
abbrev Node (a : ℕ) := (d : Fin (a+1)) × Fin (2^d.val)

abbrev Row (a T : ℕ) := Node a ⊕ (Fin (2^a) ⊕ Fin T)

def root (a : ℕ) : Node a := ⟨0, ⟨0, by simp⟩⟩
def leaf {a : ℕ} (p : Fin (2^a)) : Node a := ⟨Fin.last a, p⟩
def parent {a : ℕ} (d : Fin a) (i : Fin (2^d.val)) : Node a := ⟨d.castSucc, i⟩
def child {a : ℕ} (d : Fin a) (i : Fin (2^d.val)) (b : Bool) : Node a :=
  ⟨d.succ, ⟨2*i.val + b.toNat, by
    have hi := i.isLt
    change 2*i.val + b.toNat < 2^(d.val+1)
    rw [pow_succ]
    cases b <;> simp <;> omega⟩⟩

/-- Time zero is the root. The other `T` times label separate secret rows. -/
def timeRow {a T : ℕ} (t : Fin (T+1)) : Row a T :=
  Fin.cases (.inl (root a)) (fun s => .inr (.inr s)) t

def rowWeight {a T : ℕ} : Row a T → ℕ
  | .inl v => nodeWeight (a - v.1.val)
  | .inr (.inl _) => 1
  | .inr (.inr _) => nodeWeight a

theorem time_weight {a T : ℕ} (t : Fin (T+1)) :
    rowWeight (timeRow (a := a) t) = nodeWeight a := by
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [timeRow, rowWeight, root]
  · simp [timeRow, rowWeight]

theorem sum_node_weights (a : ℕ) :
    (∑ v : Node a, nodeWeight (a-v.1.val)) = treeTotal a := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun d => 2^d * nodeWeight (a-d)) (a+1)

def denominator (a T : ℕ) := (3*2^a-1)*T + (3*a+2)*2^a + 1

theorem row_total (a T : ℕ) :
    (∑ r : Row a T, rowWeight r) = denominator a T := by
  simp only [Fintype.sum_sum_type, rowWeight, sum_node_weights, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simpa [denominator, Nat.add_assoc] using total_row_weight a T

/-- Every strong-core candidate word induces either the first-letter
mismatch column or the indicated prefix transfer from a segment start. -/
inductive Column (a T : ℕ) where
  | internal (d : Fin a) (i : Fin (2^d.val))
  | attach (p : Fin (2^a))
  | mismatch (p : Fin (2^a))
  | transfer (p : Fin (2^a)) (start stop : Fin (T+1))

/-- For segment `p` and matching prefix length `j`, this is time `p*L+j`. -/
def segmentTime {a L : ℕ} (p : Fin (2^a)) (j : Fin (L+1)) : Fin (2^a*L+1) :=
  ⟨p.val*L + j.val, by
    have hp : p.val+1 ≤ 2^a := p.isLt
    have h := Nat.mul_le_mul_right L hp
    rw [Nat.add_mul, one_mul] at h
    have hj := j.isLt
    omega⟩

def prefixColumn {a L : ℕ} (p : Fin (2^a)) (j : Fin (L+1)) : Column a (2^a*L) :=
  if j.val = 0 then .mismatch p else .transfer p (segmentTime p 0) (segmentTime p j)

def atom {a T : ℕ} (s r : Row a T) : ℚ := if r = s then 1 else 0

def entries {a T : ℕ} : Column a T → Row a T → ℚ
  | .internal d i, r => atom (.inl (parent d i)) r -
      atom (.inl (child d i false)) r - atom (.inl (child d i true)) r
  | .attach p, r => atom (.inl (leaf p)) r - atom (.inr (.inl p)) r
  | .mismatch p, r => atom (.inr (.inl p)) r
  | .transfer p s t, r => atom (.inr (.inl p)) r - atom (timeRow s) r + atom (timeRow t) r

theorem weighted_atom {a T : ℕ} (s : Row a T) :
    (∑ r : Row a T, (rowWeight r : ℚ) * atom s r) = rowWeight s := by
  classical simp [atom, mul_ite]

theorem unit_column_payoff {a T : ℕ} (c : Column a T) :
    (∑ r : Row a T, (rowWeight r : ℚ) * entries c r) = 1 := by
  cases c with
  | internal d i =>
    simp only [entries, mul_sub, Finset.sum_sub_distrib, weighted_atom]
    change (nodeWeight (a-d.val) : ℚ) - nodeWeight (a-(d.val+1)) -
      nodeWeight (a-(d.val+1)) = 1
    have hd : a - d.val = (a - (d.val+1)) + 1 := by have := d.isLt; omega
    rw [hd, nodeWeight_succ]
    push_cast
    ring
  | attach p =>
    simp only [entries, mul_sub, Finset.sum_sub_distrib, weighted_atom]
    norm_num [rowWeight, leaf]
  | mismatch p =>
    simp only [entries, weighted_atom]
    rfl
  | transfer p s t =>
    simp only [entries, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      weighted_atom, time_weight]
    change 1 - (nodeWeight a : ℚ) + nodeWeight a = 1
    ring

theorem strong_row_strategy (a T : ℕ) :
    ∃ p : HiddenPath.Strategy (Row a T), ∀ c : Column a T,
      HiddenPath.payoff p (entries c) = 1 / (denominator a T : ℚ) := by
  have hp : (0 : ℚ) < denominator a T := by unfold denominator; positivity
  have ht : (∑ r : Row a T, (rowWeight r : ℚ)) = denominator a T := by
    exact_mod_cast row_total a T
  refine ⟨Weights.normalize _ (fun r => Nat.cast_nonneg (rowWeight r)) _ hp ht, ?_⟩
  intro c
  rw [Weights.payoff_normalize, unit_column_payoff]

/-- The candidates allowed in a column support, including both children of
an internal node and both ends of a nonempty prefix. -/
def sites {a T : ℕ} : Column a T → List (Row a T)
  | .internal d i => [.inl (parent d i), .inl (child d i false), .inl (child d i true)]
  | .attach p => [.inl (leaf p), .inr (.inl p)]
  | .mismatch p => [.inr (.inl p)]
  | .transfer p s t => [.inr (.inl p), timeRow s, timeRow t]

theorem site_of_nonzero {a T : ℕ} (c : Column a T) (r : Row a T)
    (h : entries c r ≠ 0) : r ∈ sites c := by
  contrapose! h
  cases c <;> simp_all [entries, sites, atom]

theorem column_sparsity {a T : ℕ} (c : Column a T) :
    (Finset.univ.filter (fun r => entries c r ≠ 0)).card ≤ 3 := by
  classical
  calc
    _ ≤ (sites c).toFinset.card := Finset.card_le_card (by
      intro r hr
      exact List.mem_toFinset.mpr (site_of_nonzero c r (Finset.mem_filter.mp hr).2))
    _ ≤ (sites c).length := List.toFinset_card_le _
    _ ≤ 3 := by cases c <;> simp [sites]

theorem children_distinct {a : ℕ} (d : Fin a) (i : Fin (2^d.val)) :
    child d i false ≠ child d i true := by
  intro e
  have h := congrArg (fun v : Node a => v.2.val) e
  simp [child] at h

theorem marker_ne_time {a T : ℕ} (p : Fin (2^a)) (t : Fin (T+1)) :
    (Sum.inr (.inl p) : Row a T) ≠ timeRow t := by
  refine Fin.cases ?_ (fun s => ?_) t <;> simp [timeRow]

theorem signed_entry {a T : ℕ} (c : Column a T) (r : Row a T) :
    entries c r = -1 ∨ entries c r = 0 ∨ entries c r = 1 := by
  cases c with
  | internal d i =>
    have h := children_distinct d i
    simp only [entries, atom]
    split_ifs <;> norm_num
    grind
  | attach p =>
    simp only [entries, atom]
    split_ifs <;> norm_num
  | mismatch p =>
    simp only [entries, atom]
    split_ifs <;> norm_num
  | transfer p s t =>
    have h := marker_ne_time p t
    simp only [entries, atom]
    split_ifs <;> norm_num
    grind

/-- Calibration columns followed by the public dictionary of each segment. -/
abbrev ColumnsFor (a : ℕ) (X : Type) :=
  ((d : Fin a) × Fin (2^d.val)) ⊕ (Fin (2^a) ⊕ (Fin (2^a) × X))

def classColumn {a L : ℕ} : ColumnsFor a (Fin (L+1)) → Column a (2^a*L)
  | .inl ⟨d,i⟩ => .internal d i
  | .inr (.inl p) => .attach p
  | .inr (.inr (p,j)) => prefixColumn p j

def compressColumns {a L m : ℕ} (secret : Fin (2^a) → WordFamily.Word L m) :
    ColumnsFor a (WordFamily.Word L m) → ColumnsFor a (Fin (L+1))
  | .inl u => .inl u
  | .inr (.inl p) => .inr (.inl p)
  | .inr (.inr (p,w)) => .inr (.inr (p,WordFamily.narrowLabel (secret p) (w,0)))

theorem compress_surjective {a L m : ℕ} (hm : 2 ≤ m)
    (secret : Fin (2^a) → WordFamily.Word L m) :
    Function.Surjective (compressColumns secret) := by
  rintro (u | p | ⟨p,j⟩)
  · exact ⟨.inl u,rfl⟩
  · exact ⟨.inr (.inl p),rfl⟩
  · obtain ⟨⟨w,t⟩,hw⟩ := WordFamily.narrowLabel_surjective hm (secret p) j
    refine ⟨.inr (.inr (p,w)),?_⟩
    change Sum.inr (Sum.inr (p,WordFamily.narrowLabel (secret p) (w,0))) = _
    have h : WordFamily.narrowLabel (secret p) (w,0) = j := hw
    rw [h]

/-- The column strategy can choose one representative per nonempty fiber.
Thus a saddle certificate on prefix classes yields a saddle certificate
on the full dictionary, for each particular choice of all secrets. -/
theorem dictionary_value {I : Type} [Fintype I] {a L m : ℕ} (hm : 2 ≤ m)
    (secret : Fin (2^a) → WordFamily.Word L m)
    (A : I → ColumnsFor a (Fin (L+1)) → ℚ) {v : ℚ} (hv : HiddenPath.HasValue A v) :
    HiddenPath.HasValue (fun r c => A r (compressColumns secret c)) v := by
  classical
  obtain ⟨p,q,hp,hq⟩ := hv
  let f := Function.surjInv (compress_surjective hm secret)
  have hf : ∀ c, compressColumns secret (f c) = c :=
    Function.rightInverse_surjInv (compress_surjective hm secret)
  refine ⟨p, Weights.push q f, fun c => hp _, ?_⟩
  intro r
  rw [Weights.payoff_push]
  simpa only [hf] using hq r

theorem strong_dictionary_row {a L m : ℕ} (secret : Fin (2^a) → WordFamily.Word L m) :
    ∃ p : HiddenPath.Strategy (Row a (2^a*L)), ∀ c : ColumnsFor a (WordFamily.Word L m),
      HiddenPath.payoff p (entries (classColumn (compressColumns secret c))) =
        1 / (denominator a (2^a*L) : ℚ) := by
  obtain ⟨p,h⟩ := strong_row_strategy a (2^a*L)
  exact ⟨p,fun c => h _⟩

theorem internal_count (a : ℕ) :
    Fintype.card ((d : Fin a) × Fin (2^d.val)) + 1 = 2^a := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2^d)]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Core column count including one copy of each actual candidate word. -/
theorem dictionary_card (a L m : ℕ) :
    Fintype.card (ColumnsFor a (WordFamily.Word L m)) + 1 = 2^a*m^L + 2*2^a := by
  simp only [ColumnsFor, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    WordFamily.Word, Fintype.card_fun]
  have h := internal_count a
  omega

/-- Place all named rows into their actual addresses. Unused addresses are
zero rows of the logical matrix. -/
noncomputable def placeRows {I J U : Type} [Fintype I] (place : I ↪ U)
    (A : I → J → ℚ) (u : U) (j : J) : ℚ := by
  classical
  exact ∑ i, if place i = u then A i j else 0

@[simp] theorem placeRows_at {I J U : Type} [Fintype I] (place : I ↪ U)
    (A : I → J → ℚ) (i : I) (j : J) : placeRows place A (place i) j = A i j := by
  classical simp [placeRows, place.injective.eq_iff]

theorem placeRows_value {I J U : Type} [Fintype I] [Fintype U] [Fintype J]
    (place : I ↪ U) (A : I → J → ℚ) {v : ℚ} (hv : 0 ≤ v)
    (hA : HiddenPath.HasValue A v) : HiddenPath.HasValue (placeRows place A) v := by
  classical
  obtain ⟨p,q,hp,hq⟩ := hA
  refine ⟨Weights.push p place,q,?_,?_⟩
  · intro j
    rw [Weights.payoff_push]
    simpa only [placeRows_at] using hp j
  · intro u
    by_cases h : u ∈ Set.range place
    · obtain ⟨i,rfl⟩ := h
      change HiddenPath.payoff q (fun j => placeRows place A (place i) j) ≤ v
      simpa only [placeRows_at] using hq i
    · have none (i : I) : place i ≠ u := fun e => h ⟨i,e⟩
      simpa [placeRows, none, HiddenPath.payoff] using hv

theorem placed_dictionary_value {a L m : ℕ} {U : Type} [Fintype U] (hm : 2 ≤ m)
    (secret : Fin (2^a) → WordFamily.Word L m)
    (place : Row a (2^a*L) ↪ U) (A : Row a (2^a*L) → ColumnsFor a (Fin (L+1)) → ℚ)
    {v : ℚ} (hv : 0 ≤ v) (hA : HiddenPath.HasValue A v) :
    HiddenPath.HasValue (placeRows place (fun r c => A r (compressColumns secret c))) v :=
  placeRows_value _ _ hv (dictionary_value hm secret A hA)

end Endpoint14.TreeWeights
