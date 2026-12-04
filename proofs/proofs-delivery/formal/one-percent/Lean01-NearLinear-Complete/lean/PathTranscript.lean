import AdaptiveTranscript

/-! The section 8 matrix oracle and the moving-prefix simulator.
Round numbers are zero based. A batch at round t has seen information
from vertices at positions strictly below t. Its simulated answers may
use vertex t. Rows occur at even positions and columns at odd positions. -/

namespace Paper01.Path

open Paper01.Adaptive

structure Labels (k : ℕ) (R C : Type*) where
  row : Fin (k + 1) → R
  col : Fin k → C

variable {k : ℕ} {R C : Type*} [DecidableEq R] [DecidableEq C]

def negCell (L : Labels k R C) (j : Fin k) : R × C := (L.row j.castSucc, L.col j)
def posCell (L : Labels k R C) (j : Fin k) : R × C := (L.row j.succ, L.col j)

/-- With k positive, this is the normalized partial matrix (1 + D)/2.
The positive pulse on the very last edge is controlled by bit. -/
def partialPay (L : Labels k R C) (bit : Bool) (t : ℕ) (q : R × C) : ℚ :=
  (1 + (if q.1 = L.row 0 then (1 : ℚ) / k else 0) +
    ∑ j : Fin k,
      ((if 2 * j.val + 2 ≤ t ∧ (bit = true ∨ j.val + 1 < k) ∧ q = posCell L j
        then (1 : ℚ) else 0) -
       (if 2 * j.val + 1 ≤ t ∧ q = negCell L j then (1 : ℚ) else 0))) / 2

def oracle (L : Labels k R C) (bit : Bool) : R × C → ℚ := partialPay L bit (2*k)
def simulator (L : Labels k R C) : ℕ → R × C → ℚ := partialPay L true

def UnseenEdge (L : Labels k R C) (t : ℕ) (q : R × C) : Prop :=
  ∃ j : Fin k, (t < 2*j.val+1 ∧ q = negCell L j) ∨
    (t < 2*j.val+2 ∧ q = posCell L j)

omit [DecidableEq R] [DecidableEq C] in
/-- Missing edges have neither endpoint among positions strictly below t.
The statement records the positions of *both* endpoints, including the
row endpoint on the succeeding vertex of a positive edge. -/
theorem unseen_endpoints {L : Labels k R C} {t : ℕ} {q : R × C}
    (h : UnseenEdge L t q) :
    ∃ j : Fin k,
      (t ≤ 2*j.val ∧ t ≤ 2*j.val+1 ∧ q = negCell L j) ∨
      (t ≤ 2*j.val+2 ∧ t ≤ 2*j.val+1 ∧ q = posCell L j) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j, ?_⟩
  rcases hj with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by omega, by omega, b⟩
  · exact Or.inr ⟨by omega, by omega, b⟩

theorem answer_eq_of_no_unseen (L : Labels k R C) (bit : Bool) (t : ℕ)
    (ht : t < 2*k) (q : R × C) (safe : ¬ UnseenEdge L t q) :
    simulator L t q = oracle L bit q := by
  unfold simulator oracle partialPay
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have jlt := j.isLt
  have hneg : (2*j.val+1 ≤ t ∧ q = negCell L j) ↔
      (2*j.val+1 ≤ 2*k ∧ q = negCell L j) := by
    constructor
    · rintro ⟨h,he⟩; exact ⟨by omega, he⟩
    · rintro ⟨_,he⟩
      exact ⟨by by_contra! h; exact safe ⟨j, Or.inl ⟨h, he⟩⟩, he⟩
  have hpos : (2*j.val+2 ≤ t ∧ (true = true ∨ j.val+1 < k) ∧ q = posCell L j) ↔
      (2*j.val+2 ≤ 2*k ∧ (bit = true ∨ j.val+1 < k) ∧ q = posCell L j) := by
    constructor
    · rintro ⟨hh,_,he⟩
      exact ⟨by omega, Or.inr (by omega), he⟩
    · rintro ⟨_,_,he⟩
      exact ⟨by by_contra! h; exact safe ⟨j, Or.inr ⟨h, he⟩⟩, Or.inl rfl, he⟩
  exact congrArg₂ (fun a b : ℚ => a - b)
    (ite_cond_congr (propext hpos)) (ite_cond_congr (propext hneg))

/-- Fixing the private coins, the two input bits produce the same full
adaptive transcript unless a batch queries one of the omitted edges. -/
theorem same_history_unless_unseen (L : Labels k R C)
    (ask : Rule (R × C) ℚ) {rounds : ℕ} (hr : rounds ≤ 2*k)
    (safe : ∀ t < rounds, ∀ q ∈ ask t (run ask (simulator L) t), ¬ UnseenEdge L t q) :
    run ask (fun _ => oracle L false) rounds = run ask (fun _ => oracle L true) rounds := by
  apply bit_runs_eq_unless_hit
  rintro ⟨t, ht, q, hq, h⟩
  have he (b : Bool) := answer_eq_of_no_unseen L b t (by omega) q (safe t ht q hq)
  exact h.elim (fun hn => hn (he false)) (fun hn => hn (he true))

/-- Equal revealed prefixes mean equal simulated histories before the
next batch is chosen. This statement places no independence assumption
on the batches or on the previous answers. -/
theorem same_simulated_prefix {L M : Labels k R C} (ask : Rule (R × C) ℚ)
    (rounds : ℕ)
    (rows : ∀ i : Fin (k+1), 2*i.val < rounds → L.row i = M.row i)
    (cols : ∀ j : Fin k, 2*j.val+1 < rounds → L.col j = M.col j) :
    run ask (simulator L) rounds = run ask (simulator M) rounds := by
  apply run_eq_on_simulated_queries
  intro t ht q _
  have hbase := rows 0 (by simpa using (show 0 < rounds by omega))
  unfold simulator partialPay
  rw [hbase]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have c (hh : 2*j.val + 1 ≤ t) := cols j (by omega)
  have neg (hh : 2*j.val + 1 ≤ t) : negCell L j = negCell M j := by
    unfold negCell
    rw [c hh, rows j.castSucc (by simpa using (show 2*j.val < rounds by omega))]
  have pos (hh : 2*j.val + 2 ≤ t) : posCell L j = posCell M j := by
    unfold posCell
    rw [c (by omega), rows j.succ (by change 2*(j.val+1) < rounds; omega)]
  by_cases hn : 2*j.val+1 ≤ t <;> by_cases hp : 2*j.val+2 ≤ t
  · simp [hn, hp, neg hn, pos hp]
  · simp [hn, hp, neg hn]
  · omega
  · simp [hn, hp]

#print axioms same_history_unless_unseen
#print axioms same_simulated_prefix
end Paper01.Path
