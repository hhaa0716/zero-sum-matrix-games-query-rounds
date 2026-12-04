import SingleLog.RectangleMean

/-! The cumulative scanning rule of Appendix A.6.1. Its inputs are finite
initial samples and two length-K lists of selected actions at each stage.
The local selection function can carry its wealth process in its state. -/
namespace Paper01.SingleLog.CumulativeScan
open Finset RectangleRun

structure State (n T : ℕ) (W : Type) where
  time : ℕ
  rowViol : Finset (Fin n)
  colViol : Finset (Fin n)
  rowScore : Fin n → Fin T → ℚ
  colScore : Fin n → Fin T → ℚ
  memory : W

structure Moves (n K : ℕ) (W : Type) where
  row : Fin K → Fin n
  col : Fin K → Fin n
  memory : W

variable {n T K m : ℕ} {W Y : Type}

def support (f : Fin K → Fin n) : Finset (Fin n) := univ.image f

theorem support_card (f : Fin K → Fin n) : (support f).card ≤ K := by
  exact card_image_le.trans (by simp)

def strictViol (initial : Finset (Fin n)) (score : Fin n → Fin T → ℚ) : Finset (Fin n) :=
  univ.filter fun i => ∃ q, ∀ j ∈ initial, ∀ r, score j r < score i q

theorem strictViol_disjoint (initial : Finset (Fin n)) (score : Fin n → Fin T → ℚ) :
    Disjoint initial (strictViol initial score) := by
  apply disjoint_left.mpr
  intro i hi hv
  obtain ⟨_,q,hq⟩ := mem_filter.mp hv
  exact (lt_irrefl _) (hq i hi q)

def baseline (d : Moves n K W) (A : Table n) : ℚ :=
  (∑ a, A (d.row a,d.col a)) / K

def rowGain (d : Moves n K W) (A : Table n) (i : Fin n) : ℚ :=
  (∑ a, A (i,d.col a)) / K - baseline d A

def colGain (d : Moves n K W) (A : Table n) (j : Fin n) : ℚ :=
  baseline d A - (∑ a, A (d.row a,j)) / K

def addGain (t : ℕ) (old : Fin n → Fin T → ℚ) (gain : Fin n → ℚ) (i : Fin n)
    (q : Fin T) : ℚ := old i q + if q.val = t then 0 else gain i

structure Local (n T K m : ℕ) (W Y : Type) where
  rowSample : Fin m → Fin n
  colSample : Fin m → Fin n
  initial : W
  select : State n T W → Table n → Moves n K W
  result : State n T W → Moves n K W → Y
  defaultResult : Y

namespace Local
variable (L : Local n T K m W Y)

def update (s : State n T W) (d : Moves n K W) (A : Table n) : State n T W :=
  let r := addGain s.time s.rowScore (rowGain d A)
  let c := addGain s.time s.colScore (colGain d A)
  ⟨s.time+1, s.rowViol ∪ strictViol (support L.rowSample) r,
    s.colViol ∪ strictViol (support L.colSample) c, r, c, d.memory⟩

def algorithm : Algorithm n (State n T W) (Moves n K W) Y where
  initial := ⟨0,∅,∅,fun _ _ => 0, fun _ _ => 0,L.initial⟩
  rows := fun s => support L.rowSample ∪ s.rowViol
  cols := fun s => support L.colSample ∪ s.colViol
  compute := L.select
  rowSupport := fun d => support d.row
  colSupport := fun d => support d.col
  advance := L.update
  output := L.result
  defaultOutput := L.defaultResult

private theorem mask_col (d : Moves n K W) (A : Table n) (i : Fin n) (a : Fin K) :
    Algorithm.mask (L.algorithm.lines d) A (i,d.col a) = A (i,d.col a) := by
  have mem : (i,d.col a) ∈ L.algorithm.lines d := mem_union_right _ (mem_product.mpr
    ⟨mem_univ _, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩)
  simp [Algorithm.mask, mem]

private theorem mask_row (d : Moves n K W) (A : Table n) (a : Fin K) (j : Fin n) :
    Algorithm.mask (L.algorithm.lines d) A (d.row a,j) = A (d.row a,j) := by
  have mem : (d.row a,j) ∈ L.algorithm.lines d := mem_union_left _ (mem_product.mpr
    ⟨mem_image.mpr ⟨a, mem_univ _, rfl⟩, mem_univ _⟩)
  simp [Algorithm.mask, mem]

/-- The deviation tested after a support scan, including its shared
observed baseline, agrees exactly with the deviation on the unknown table. -/
theorem scan_exact (d : Moves n K W) (A : Table n) :
    rowGain d (Algorithm.mask (L.algorithm.lines d) A) = rowGain d A ∧
    colGain d (Algorithm.mask (L.algorithm.lines d) A) = colGain d A := by
  constructor
  · funext i
    simp only [rowGain, baseline, L.mask_col]
  · funext j
    simp only [colGain, baseline, L.mask_row]

theorem stage_time (A : Table n) (t : ℕ) : (L.algorithm.stage A t).time = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact congrArg Nat.succ ih

def selections (A : Table n) (t : ℕ) := L.algorithm.moves (L.algorithm.stage A t) A

theorem stage_score (A : Table n) (t : ℕ) (i : Fin n) (q : Fin T) :
    (L.algorithm.stage A t).rowScore i q =
        (∑ a ∈ range t, if q.val = a then 0 else rowGain (L.selections A a) A i) ∧
      (L.algorithm.stage A t).colScore i q =
        ∑ a ∈ range t, if q.val = a then 0 else colGain (L.selections A a) A i := by
  induction t with
  | zero => simp [Algorithm.stage, algorithm]
  | succ t ih =>
    let d := L.selections A t
    have ex := L.scan_exact d A
    change
      addGain (L.algorithm.stage A t).time (L.algorithm.stage A t).rowScore
        (rowGain d (Algorithm.mask (L.algorithm.lines d) A)) i q = _ ∧
      addGain (L.algorithm.stage A t).time (L.algorithm.stage A t).colScore
        (colGain d (Algorithm.mask (L.algorithm.lines d) A)) i q = _
    simp only [addGain, L.stage_time, ex.1, ex.2, ih.1, ih.2, sum_range_succ, d]
    exact ⟨trivial,trivial⟩

private theorem retained_mono (A : Table n) :
    Monotone (fun t => L.algorithm.rectangle (L.algorithm.stage A t)) := by
  apply monotone_nat_of_le_succ
  intro t p hp
  obtain ⟨hr,hc⟩ := mem_product.mp hp
  apply mem_product.mpr
  constructor
  · exact mem_union.mpr ((mem_union.mp hr).imp_right (mem_union_left _))
  · exact mem_union.mpr ((mem_union.mp hc).imp_right (mem_union_left _))

theorem excluded (A : Table n) (t : ℕ) :
    Disjoint (support L.rowSample) (L.algorithm.stage A t).rowViol ∧
    Disjoint (support L.colSample) (L.algorithm.stage A t).colViol := by
  induction t with
  | zero => simp [Algorithm.stage, algorithm]
  | succ t ih =>
    exact ⟨Finset.disjoint_union_right.mpr ⟨ih.1, strictViol_disjoint ..⟩,
      Finset.disjoint_union_right.mpr ⟨ih.2, strictViol_disjoint ..⟩⟩

/-- After any tape-dependent local selection, the cached execution pays
at most the sample-plus-violator rectangle and its preceding whole lines.
The bound includes repeated slots and multiple omitted-stage violations. -/
theorem raw_bill (A : Table n) (t : ℕ) :
    Protocol.distinct L.algorithm.batch A (2*t+1) ≤
      (m+(L.algorithm.stage A t).rowViol.card)*(m+(L.algorithm.stage A t).colViol.card) +
        2*n*K*t := by
  refine (L.algorithm.distinct_le A t K (fun _ h => L.retained_mono A h)
    (fun _ _ => support_card _) (fun _ _ => support_card _)).trans ?_
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul
  · exact (card_union_le _ _).trans (Nat.add_le_add_right (support_card _) _)
  · exact (card_union_le _ _).trans (Nat.add_le_add_right (support_card _) _)

/-- For a previously unretained action the last quiet check bounds each
omitted-stage copy by any bound applying to every initial copy. -/
theorem quiet_score (initial : Finset (Fin n)) (score : Fin n → Fin T → ℚ)
    (i : Fin n) (q : Fin T) (R : ℚ) (quiet : i ∉ strictViol initial score)
    (bounded : ∀ j ∈ initial, ∀ r, score j r ≤ R) : score i q ≤ R := by
  by_contra! above
  apply quiet
  exact mem_filter.mpr ⟨mem_univ _, q, fun j hj r => (bounded j hj r).trans_lt above⟩

theorem row_retained (A : Table n) (i : Fin n) (t : ℕ) :
    i ∈ L.algorithm.rows (L.algorithm.stage A t) ↔
    i ∈ support L.rowSample ∨ ∃ b < t,
      i ∈ strictViol (support L.rowSample) (L.algorithm.stage A (b+1)).rowScore := by
  induction t with
  | zero => simp [Algorithm.stage, algorithm]
  | succ t ih =>
    have eq : i ∈ L.algorithm.rows (L.algorithm.stage A (t+1)) ↔
        i ∈ L.algorithm.rows (L.algorithm.stage A t) ∨
        i ∈ strictViol (support L.rowSample) (L.algorithm.stage A (t+1)).rowScore := by
      change i ∈ _ ∪ (_ ∪ _) ↔ i ∈ (_ ∪ _) ∨ _
      simp only [mem_union, or_assoc]
      rfl
    rw [eq, ih]
    constructor
    · rintro (old | new)
      · exact old.imp_right fun ⟨b,hb,h⟩ => ⟨b,by omega,h⟩
      · exact Or.inr ⟨t,by omega,new⟩
    · rintro (seed | ⟨b,hb,h⟩)
      · exact Or.inl (Or.inl seed)
      · by_cases e : b=t
        · exact Or.inr (e ▸ h)
        · exact Or.inl (Or.inr ⟨b,by omega,h⟩)

theorem col_retained (A : Table n) (i : Fin n) (t : ℕ) :
    i ∈ L.algorithm.cols (L.algorithm.stage A t) ↔
    i ∈ support L.colSample ∨ ∃ b < t,
      i ∈ strictViol (support L.colSample) (L.algorithm.stage A (b+1)).colScore := by
  induction t with
  | zero => simp [Algorithm.stage, algorithm]
  | succ t ih =>
    have eq : i ∈ L.algorithm.cols (L.algorithm.stage A (t+1)) ↔
        i ∈ L.algorithm.cols (L.algorithm.stage A t) ∨
        i ∈ strictViol (support L.colSample) (L.algorithm.stage A (t+1)).colScore := by
      change i ∈ _ ∪ (_ ∪ _) ↔ i ∈ (_ ∪ _) ∨ _
      simp only [mem_union, or_assoc]
      rfl
    rw [eq, ih]
    constructor
    · rintro (old | new)
      · exact old.imp_right fun ⟨b,hb,h⟩ => ⟨b,by omega,h⟩
      · exact Or.inr ⟨t,by omega,new⟩
    · rintro (seed | ⟨b,hb,h⟩)
      · exact Or.inl (Or.inl seed)
      · by_cases e : b=t
        · exact Or.inr (e ▸ h)
        · exact Or.inl (Or.inr ⟨b,by omega,h⟩)

/-- Both moment hypotheses count the actual labels added by this cumulative
scanner. The conclusion counts entries in the corrected transcript. -/
theorem corrected_paid {Ω : Type} [Fintype Ω] (law : Ω → ℝ) (t d : ℕ)
    (F : Ω → Local n T K (RectangleMean.seedSize n d) W Y)
    (g : Ω → State n T W → Table n → Moves n K W)
    (test : Ω → State n T W → Table n → Prop) (A : Table n)
    (hn : 0<n) (hd : 0<d) (hKt : K*t≤d) (hp : ∀ w, 0≤law w) (hprob : ∑ w, law w = 1)
    (same : ∀ w s M, ¬test w s M → g w s M = (F w).select s M)
    (rMoment : Area.mean law (fun w => (((F w).algorithm.stage A t).rowViol.card:ℝ)^2) ≤ 2*n*d)
    (cMoment : Area.mean law (fun w => (((F w).algorithm.stage A t).colViol.card:ℝ)^2) ≤ 2*n*d)
    [∀ w, Decidable ((F w).algorithm.triggered (test w) A t)]
    (rare : Area.mean law (fun w => if (F w).algorithm.triggered (test w) A t then 1 else 0) ≤
        1/(8*(2*(n:ℝ))^3)) :
    Area.mean law (fun w => (RectangleMean.paid ((F w).algorithm.withCompute (g w)) A t:ℝ)) ≤
        15*n*d ∧
      (2:ℝ)/3 ≤ Area.mean law (fun w =>
        if RectangleMean.paid ((F w).algorithm.withCompute (g w)) A t ≤ min (n*n) (45*n*d)
        then 1 else 0) := by
  apply RectangleMean.corrected_expected_paid law (fun w => (F w).algorithm) g test A t K d
    hn hd hKt hp hprob same (fun w _ h => (F w).retained_mono A h)
    (fun _ _ _ => support_card _) (fun _ _ _ => support_card _)
    (fun w => ((F w).algorithm.stage A t).rowViol.card)
    (fun w => ((F w).algorithm.stage A t).colViol.card) _ _ rMoment cMoment rare
  · intro w
    exact (card_union_le _ _).trans (Nat.add_le_add_right (support_card _) _)
  · intro w
    exact (card_union_le _ _).trans (Nat.add_le_add_right (support_card _) _)

#print axioms scan_exact
#print axioms stage_score
#print axioms raw_bill
#print axioms corrected_paid
end Local
end Paper01.SingleLog.CumulativeScan
