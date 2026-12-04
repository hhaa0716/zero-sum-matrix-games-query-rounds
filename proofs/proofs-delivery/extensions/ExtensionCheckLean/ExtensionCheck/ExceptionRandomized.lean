import ExtensionCheck.ExceptionScan
import Mathlib.Data.Fintype.BigOperators

/-! Appendix L: independently activate the stopped adjacency-query scan with
probability p and choose a uniform cyclic shift. The measure is explicit on
the finite private tape space; both successful outputs and all costs refer to
the resulting run. -/
namespace Paper01.Graph.ExceptionRandomized

open Finset
open scoped Classical

abbrev Tape (h : ℕ) := Bool × Fin h

noncomputable def weight {h : ℕ} (p : ℝ) (t : Tape h) : ℝ :=
  (if t.1 then p else 1-p) / h

noncomputable def expectation {h : ℕ} (p : ℝ) (F : Tape h → ℝ) : ℝ :=
  ∑ t, weight p t * F t

theorem nonnegative {h : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (t : Tape h) :
    0 ≤ weight p t := by
  rcases t with ⟨c,w⟩
  cases c <;> simp [weight, div_nonneg, hp, sub_nonneg.mpr h1]

theorem expectation_formula {h : ℕ} (p : ℝ) (F : Tape h → ℝ) :
    expectation p F = (p/h)*(∑ w : Fin h, F (true,w)) +
      ((1-p)/h)*(∑ w : Fin h, F (false,w)) := by
  rw [expectation, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [weight, Finset.mul_sum]

theorem normalized {h : ℕ} [NeZero h] (p : ℝ) : (∑ t : Tape h, weight p t) = 1 := by
  have H := expectation_formula p (fun _ : Tape h => (1:ℝ))
  simp [expectation] at H
  rw [H]

theorem gated_expectation {h : ℕ} (p : ℝ) (F : Fin h → ℝ) :
    expectation p (fun t : Tape h => if t.1 then F t.2 else 0) =
      p * ((∑ w : Fin h, F w)/h) := by
  rw [expectation_formula]
  simp
  ring

theorem gated_mass {h : ℕ} [NeZero h] (p : ℝ) :
    expectation p (fun t : Tape h => if t.1 then 1 else 0) = p := by
  rw [gated_expectation (F:=fun _ => 1)]
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  simp [hn]



open ExceptionScan ObservedMatching DegreeException HiddenSearch

variable {h n : ℕ} [NeZero h]

def fullMark (d : ℕ) (candidate : Fin h → Fin n) (board : Fin n → Fin n → Bool) : Fin h → Bool :=
  fun w => decide (d+1 ≤ (columnNeighbors board (candidate w)).card)

/-- Each batch in the trace requests all rows of its selected physical columns. -/
def trace (d : ℕ) (candidate : Fin h → Fin n) (reserve : Finset (Fin n))
    (qs : List (Finset (Fin h))) (board : Fin n → Fin n → Bool) (t : Tape h) :
    List (Finset (Fin n)) :=
  if t.1 then submitted candidate (fullMark d candidate board) t.2 reserve qs else []

/-- Only the activation bit and the recorded responses in scanned columns
enter the output decoder. -/
noncomputable def answer (d : ℕ) (work : Bool) (read : Finset (Fin n))
    (bits : ↥read → Fin n → Bool) : Option (Witness (Fin n) (Fin n) (d+1)) :=
  if work then decodeBits read bits d else none

def succeeds (d : ℕ) (board : Fin n → Fin n → Bool)
    (ans : Option (Witness (Fin n) (Fin n) (d+1))) : Prop :=
  ∃ w, ans = some w ∧ Valid (columnNeighbors board) w ∧
    ∀ k, HasMatching (columnNeighbors board) k → k ≤ d+1

omit [NeZero h] in
/-- Enumerate the public physical candidate set before observing any bits.
The last equivalence transfers the full-degree promise directly. -/
theorem public_enumeration (H : Finset (Fin n)) (hcard : H.card = h) :
    ∃ candidate : Fin h → Fin n, Function.Injective candidate ∧ univ.image candidate = H ∧
      ∀ P : Fin n → Prop, (∃ u, P (candidate u)) ↔ ∃ j ∈ H, P j := by
  let e : Fin h ≃ ↥H := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let f (u : Fin h) : Fin n := (e u).val
  have spec (j : Fin n) : (∃ u, f u = j) ↔ j ∈ H := by
    constructor
    · rintro ⟨u,rfl⟩
      exact (e u).property
    · intro hj
      exact ⟨e.symm ⟨j,hj⟩, by simp [f]⟩
  refine ⟨f, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext j
    simpa only [mem_image, mem_univ, true_and] using spec j
  · intro P
    constructor
    · rintro ⟨u,hp⟩
      exact ⟨f u, (spec _).1 ⟨u,rfl⟩, hp⟩
    · rintro ⟨j,hj,hp⟩
      obtain ⟨u,rfl⟩ := (spec j).2 hj
      exact ⟨u,hp⟩

theorem randomized_upper {d b : ℕ} (hb : 0 < b) (hn : d+1 ≤ n)
    (candidate : Fin h → Fin n) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ t : Tape h, 0 ≤ weight p t) ∧ (∑ t : Tape h, weight p t) = 1 ∧
    ∃ (reserve : Finset (Fin n)) (qs : List (Finset (Fin h))),
      reserve.card = d+1 ∧ qs.length = b ∧
      (∀ (board : Fin n → Fin n → Bool) (t : Tape h), (trace d candidate reserve qs board t).length ≤ b) ∧
      ∀ board : Fin n → Fin n → Bool, (∀ c, d ≤ (columnNeighbors board c).card) →
        (∃ u, d+1 ≤ (columnNeighbors board (candidate u)).card) →
        (univ.biUnion (columnNeighbors board)).card ≤ d+1 →
        let T := trace d candidate reserve qs board
        let output := fun (t : Tape h) => answer d t.1 (covered (T t)) (fun c i => board i c.val)
        expectation p (fun t => if succeeds d board (output t) then 1 else 0) = p ∧
        expectation p (fun t => (n * volume (T t) : ℕ)) ≤
          p * (n*((d+1:ℕ) + ((h:ℝ)*(b+1)/(2*b)+1/2))) := by
  obtain ⟨reserve, _, hr⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := d+1) (by simpa using hn)
  obtain ⟨qs, hl, hw⟩ := working_upper (d:=d) hb candidate reserve hr
  refine ⟨nonnegative hp h1, normalized p, reserve, qs, hr, hl, ?_, ?_⟩
  · intro board t
    rcases t with ⟨flag,w⟩
    cases flag with
    | false => simp [trace]
    | true => exact (num_batches candidate (fullMark d candidate board) w reserve qs).trans hl.le
  · intro board hd ht ha
    obtain ⟨hgood, hmean⟩ := hw board hd ht ha
    let T := trace d candidate reserve qs board
    let output (t : Tape h) := answer d t.1 (covered (T t)) (fun c i => board i c.val)
    change expectation p (fun t => if succeeds d board (output t) then 1 else 0) = p ∧ _
    have success_iff (t : Tape h) : succeeds d board (output t) ↔ t.1 = true := by
      rcases t with ⟨flag,w⟩
      cases flag with
      | false => simp [succeeds, output, answer]
      | true =>
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        exact (hgood w).2
    constructor
    · simpa only [success_iff] using gated_mass (h:=h) p
    · let cost (w : Fin h) : ℝ := (n * volume
          (submitted candidate (fullMark d candidate board) w reserve qs) : ℕ)
      have eqcost (t : Tape h) :
          ((n * volume (T t) : ℕ) : ℝ) = if t.1 then cost t.2 else 0 := by
        rcases t with ⟨flag,w⟩
        cases flag <;> simp [T, trace, volume, cost]
      change expectation p (fun t => ((n * volume (T t) : ℕ) : ℝ)) ≤ _
      simp_rw [eqcost]
      rw [gated_expectation]
      exact mul_le_mul_of_nonneg_left hmean hp

/-- The additive error after normalization is independent of the batch cap. -/
theorem relative_bound {n h b d : ℕ} (hn : 0 < n) (hh : 0 < h) (hb : 0 < b)
    {p cost : ℝ} (hcost : cost ≤ p*((n:ℝ)*(((d+1:ℕ):ℝ)+((h:ℝ)*(b+1)/(2*b)+1/2)))) :
    cost / ((n:ℝ)*h) ≤ p*((b+1)/(2*b)) + p*(((d+1:ℕ):ℝ)+1/2)/h := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  apply (div_le_iff₀ (mul_pos hn' hh')).2
  refine hcost.trans_eq ?_
  field_simp
  ring

#print axioms randomized_upper
end Paper01.Graph.ExceptionRandomized
