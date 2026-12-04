import GuardPayoffs
import NearSimulation

/-! Exact causal replay for the prepended-batch lower bound. The integer
index is zero based: batch zero reveals the new active column prefix,
and at batch m+1 the old shell simulator performs its batch m. -/

namespace Paper01.GuardReplay

open Paper01.NearSimulation Paper01.Adaptive Paper01.NearBoards

variable {n r : ℕ} {t : ℕ → ℕ}

/-- The first active shell ends at rank k. -/
def sizes (k : ℕ) (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => k
  | a+1 => t (a+1)

theorem sizes_mono (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) : sizes k t b ≤ sizes k t a := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (ht.mono (show 1 ≤ b+1 by omega) hbr).trans hk
  | succ a =>
    cases b with
    | zero => omega
    | succ b => exact ht.mono hab hbr

private theorem board_core (ht : Thresholds n r t) (k : ℕ) (row col : Equiv.Perm (Fin n))
    (b : Bool) (i j : Fin n) (inside : (col.symm j).val < k) :
    board r (sizes k t) row col b i j = board r t row col b i j := by
  have endEq : sizes k t r = t r := by
    cases r with
    | zero => exact (Nat.lt_irrefl 0 ht.positive).elim
    | succ a => rfl
  rw [board_eq,board_eq,endEq]
  have bound : (col.symm j).val < sizes k t (row.symm i).val ↔
      (col.symm j).val < t (row.symm i).val := by
    cases he : (row.symm i).val with
    | zero => simp [sizes,inside,ht.start]
    | succ a => rfl
  simp only [bound]
  rfl

def key (k : ℕ) (t : ℕ → ℕ) (m : ℕ) (w : World n) :=
  match m with
  | 0 => prefixKey (fun _ => n) 0 w
  | m+1 => prefixKey (sizes k t) m w

def sim (r k : ℕ) (t : ℕ → ℕ) (w : World n) (m : ℕ) (q : Cell n) : ℚ :=
  if (w.2.symm q.2).val < k then
    match m with
    | 0 => 0
    | m+1 => NearSimulation.sim r (sizes k t) w m q
  else 1

def region (r k : ℕ) (t : ℕ → ℕ) (w : World n) (m : ℕ) (q : Cell n) : Prop :=
  match m with
  | 0 => (w.1.symm q.1).val < r ∧ (w.2.symm q.2).val < k
  | m+1 => NearOracle.region r (sizes k t) w.1 w.2 m q

theorem prefix_answer (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (w w' : World n) {u v : ℕ} (huv : u < v) (hv : v ≤ 2*r)
    (he : key k t v w = key k t v w') (q : Cell n) :
    sim r k t w u q = sim r k t w' u q := by
  cases v with
  | zero => omega
  | succ v =>
    have hk' : prefixKey (sizes k t) v w = prefixKey (sizes k t) v w' := he
    have col := ((prefixKey_eq (sizes k t) v w w').mp hk').2
    have hcap : sizes k t (v/2) ≤ k :=
      sizes_mono ht hk 0 (v/2) (by omega) (by omega)
    have mem := inverse_lt_iff w.2 w'.2 col q.2 hcap
    by_cases h : (w.2.symm q.2).val < k
    · simp only [sim,h,mem.mp h,if_true]
      cases u with
      | zero => rfl
      | succ u =>
        exact answer_from_prefix r (sizes k t) (sizes_mono ht hk) w w' u v (by omega) (by omega) hk' q
    · have h' : ¬ (w'.2.symm q.2).val < k := fun x => h (mem.mpr x)
      simp [sim,h,h']

theorem same_prefix (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (ask : Rule (Cell n) ℚ) (w w' : World n) {v : ℕ} (hv : v ≤ 2*r)
    (he : key k t v w = key k t v w') :
    run ask (sim r k t w) v = run ask (sim r k t w') v :=
  run_eq_on_simulated_queries ask _ _ v fun _ hu q _ => prefix_answer ht hk w w' hu hv he q

theorem visible (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (ask : Rule (Cell n) ℚ) (w w' : World n) {v : ℕ} (hv : v ≤ 2*r)
    (he : key k t v w = key k t v w') :
    ask v (run ask (sim r k t w) v) = ask v (run ask (sim r k t w') v) :=
  congrArg (ask v) (same_prefix ht hk ask w w' hv he)

theorem real_answer (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (w : World n) (b : Bool) {m : ℕ} (hm : m < 2*r) (q : Cell n)
    (safe : ¬region r k t w m q) :
    sim r k t w m q = GuardPayoffs.guard r t k w.1 w.2 b q.1 q.2 := by
  cases m with
  | zero =>
    apply Eq.symm
    by_contra! hd
    exact safe (GuardPayoffs.first_discrepancy k w.1 w.2 b q.1 q.2 hd)
  | succ m =>
    by_cases h : (w.2.symm q.2).val < k
    · simp only [sim,h,if_true,GuardPayoffs.guard]
      exact (NearOracle.eq_of_safe r (sizes k t) w.1 w.2 b m (by omega) (sizes_mono ht hk) q safe).trans
        (board_core ht k w.1 w.2 b q.1 q.2 h)
    · simp [sim,h,GuardPayoffs.guard]

theorem replay (ht : Thresholds n r t) {k : ℕ} (hk : t 1 ≤ k)
    (ask : Rule (Cell n) ℚ) (w : World n) (b : Bool) (rounds : ℕ) (hr : rounds ≤ 2*r)
    (hsafe : ∀ m < rounds, ∀ q ∈ ask m (run ask (sim r k t w) m), ¬region r k t w m q) :
    run ask (sim r k t w) rounds =
      run ask (fun _ q => GuardPayoffs.guard r t k w.1 w.2 b q.1 q.2) rounds :=
  run_eq_on_simulated_queries ask _ _ rounds fun m hm q hq =>
    real_answer ht hk w b (lt_of_lt_of_le hm hr) q (hsafe m hm q hq)

#print axioms visible
#print axioms replay

end Paper01.GuardReplay
