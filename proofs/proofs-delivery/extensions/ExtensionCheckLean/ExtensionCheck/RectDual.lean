import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! The change of orientation in Appendix K, with finite actions and exact observations.
The companion bridge identifies these definitions with the historical manuscript interfaces. -/
namespace Paper01.ExtensionCheck.RectDual
open Finset
noncomputable section

variable {I J : Type*}

def reverse {R : Type*} [Sub R] [One R] (A : I → J → R) (j : J) (i : I) : R := 1 - A i j

@[simp] theorem reverse_reverse {R : Type*} [AddCommGroup R] [One R] (A : I → J → R) :
    reverse (reverse A) = A := by funext i j; simp [reverse]

abbrev Mix (K : Type*) [Fintype K] := stdSimplex ℝ K
def mean {K : Type*} [Fintype K] (x : Mix K) (f : K → ℝ) := ∑ i, x.val i * f i

theorem mean_reverse {K : Type*} [Fintype K] (x : Mix K) (f : K → ℝ) :
    mean x (fun i => 1 - f i) = 1 - mean x f := by
  simp [mean, mul_sub, sum_sub_distrib, x.property.2]

section Geometry
variable [Fintype I] [Fintype J]

/-- Both players certify the same value against every pure deviation. -/
def HasValue (A : I → J → ℝ) (v : ℝ) :=
  ∃ (x : Mix I) (y : Mix J), (∀ j, v ≤ mean x (fun i => A i j)) ∧
    (∀ i, mean y (A i) ≤ v)

theorem reverse_value {A : I → J → ℝ} {v : ℝ} (h : HasValue A v) :
    HasValue (reverse A) (1 - v) := by
  obtain ⟨x, y, hx, hy⟩ := h
  refine ⟨y, x, ?_, ?_⟩
  · intro i
    change 1 - v ≤ mean y (fun j => 1 - A i j)
    rw [mean_reverse]
    exact sub_le_sub_left (hy i) _
  · intro j
    change mean x (fun i => 1 - A i j) ≤ 1 - v
    rw [mean_reverse]
    exact sub_le_sub_left (hx j) _

theorem value_iff (A : I → J → ℝ) (v : ℝ) :
    HasValue (reverse A) (1 - v) ↔ HasValue A v :=
  ⟨fun h => by simpa using reverse_value h, reverse_value⟩

variable [Nonempty I] [Nonempty J]

def gap (A : I → J → ℝ) (x : Mix I) (y : Mix J) :=
  univ.sup' univ_nonempty (fun i => mean y (A i)) -
    univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))

theorem gap_le_iff (A : I → J → ℝ) (x : Mix I) (y : Mix J) (s : ℝ) :
    gap A x y ≤ s ↔ ∀ i j, mean y (A i) - mean x (fun k => A k j) ≤ s := by
  constructor
  · intro h i j
    have p := le_sup' (fun t => mean y (A t)) (mem_univ i)
    have q := inf'_le (fun t => mean x (fun k => A k t)) (mem_univ j)
    unfold gap at h
    linarith
  · intro h
    unfold gap
    apply sub_le_iff_le_add.mpr
    apply sup'_le
    intro i _
    apply sub_le_iff_le_add'.mp
    apply le_inf'
    intro j _
    linarith [h i j]

theorem gap_reverse (A : I → J → ℝ) (x : Mix I) (y : Mix J) :
    gap (reverse A) y x = gap A x y := by
  have eqb (s : ℝ) : gap (reverse A) y x ≤ s ↔ gap A x y ≤ s := by
    rw [gap_le_iff, gap_le_iff]
    constructor
    · intro h i j
      have b := h j i
      change mean x (fun k => 1 - A k j) - mean y (fun l => 1 - A i l) ≤ s at b
      rw [mean_reverse, mean_reverse] at b
      linarith
    · intro h j i
      change mean x (fun k => 1 - A k j) - mean y (fun l => 1 - A i l) ≤ s
      rw [mean_reverse, mean_reverse]
      linarith [h i j]
  exact le_antisymm ((eqb _).2 le_rfl) ((eqb _).1 le_rfl)

end Geometry

section Queries
variable {R : Type*} [AddCommGroup R] [One R]

abbrev History (K V : Type*) := List (List (K × V))
abbrev Rule (K V : Type*) := ℕ → History K V → List K

def run {K V : Type*} (ask : Rule K V) (oracle : K → V) : ℕ → History K V
  | 0 => []
  | t+1 =>
    let h := run ask oracle t
    ((ask t h).map (fun k => (k, oracle k))) :: h

/-- Reconstruct the reversed game's history using only the physical observations. -/
def decode (h : History (I × J) R) : History (J × I) R :=
  h.map (List.map (fun e => (e.1.swap, 1 - e.2)))

def pullRule (ask : Rule (J × I) R) : Rule (I × J) R :=
  fun t h => (ask t (decode h)).map Prod.swap

theorem run_decode (A : I → J → R) (ask : Rule (J × I) R) (t : ℕ) :
    decode (run (pullRule ask) (Function.uncurry A) t) =
      run ask (Function.uncurry (reverse A)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, pullRule, decode, List.map_cons, List.map_map]
    change _ :: decode (run (pullRule ask) (Function.uncurry A) t) = _
    rw [ih]
    congr 1
    simp [decode] at ih
    rw [ih]
    rfl

def paid {K V : Type*} [DecidableEq K] (h : History K V) : ℕ :=
  (h.flatten.map Prod.fst).toFinset.card

private theorem addresses_decode (h : History (I × J) R) :
    ((decode h).flatten.map Prod.fst) = (h.flatten.map Prod.fst).map Prod.swap := by
  induction h with
  | nil => rfl
  | cons batch h ih =>
    simp_all [decode, List.map_map, Function.comp_def]

theorem paid_decode [DecidableEq I] [DecidableEq J] (h : History (I × J) R) :
    paid (decode h) = paid h := by
  unfold paid
  rw [addresses_decode]
  let e : (I × J) ↪ (J × I) := (Equiv.prodComm I J).toEmbedding
  have eqset (l : List (I × J)) : (l.map Prod.swap).toFinset = l.toFinset.map e := by
    ext k
    rcases k with ⟨j,i⟩
    simp [e]
  rw [eqset, Finset.card_map]

theorem run_paid (A : I → J → R) (ask : Rule (J × I) R) (t : ℕ)
    [DecidableEq I] [DecidableEq J] :
    paid (run (pullRule ask) (Function.uncurry A) t) =
      paid (run ask (Function.uncurry (reverse A)) t) := by
  rw [← run_decode, paid_decode]

end Queries
end
end Paper01.ExtensionCheck.RectDual
