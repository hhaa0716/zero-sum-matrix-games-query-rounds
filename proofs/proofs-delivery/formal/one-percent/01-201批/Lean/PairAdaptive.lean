import PairBase

/-! Common simulator for the nested terminal pair. Each returned value
uses a single coordinate of the background table. This locality is needed
when counting first exposures to background noise. On its last batch it
answers according to the weak board, after all addresses are fixed. -/
namespace Paper01.PairAdaptive
open NearSimulation Adaptive PairBase Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} [NeZero n] [NeZero d]

def reply (r : ℕ) (t : ℕ → ℕ) (m : ℕ) (L : Labels n) (j : ℕ)
    (q : Cell n) (v : Fin d) : ℚ :=
  if j < 2*r+1 then
    if GuardReplay.sim r (t 0) t L.1 j q = 1 ∨ v = 0 then 1 else 0
  else if q.2 = term L then 0
  else if shell r t L q = 1 ∨ v = 0 ∨ (q.1 ∈ F m L ∧ q.2 ∈ U t r L) then 1 else 0

def sim (r : ℕ) (t : ℕ → ℕ) (m : ℕ) (w : PairBase.World n d) (j : ℕ)
    (q : Cell n) : ℚ := reply r t m w.1 j q (w.2 q)

theorem last_weak (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (w : PairBase.World n d)
    (j : ℕ) (hlast : 2*r+1 ≤ j) (q : Cell n) :
    sim r t m w j q = board r t m g false w q.1 q.2 := by
  simp [sim,reply,board,hit,not_lt.mpr hlast]

theorem same_trace_F (r : ℕ) (t : ℕ → ℕ) (m : ℕ) (w : NearSimulation.World n)
    (e e' : Equiv.Perm (Fin n)) (z : Noise n d) (ask : Rule (Cell n) ℚ) (rounds : ℕ)
    (h : ∀ i : Fin n, (e.symm i).val<m ↔ (e'.symm i).val<m) :
    run ask (sim r t m ((w,e),z)) rounds = run ask (sim r t m ((w,e'),z)) rounds := by
  apply run_eq_on_simulated_queries
  intro j _ q _
  have f : F m (w,e) = F m (w,e') := by
    ext i
    simpa [F] using h i
  simp only [sim,reply,f,term,shell,U]

def rowcol (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (j : ℕ) (L : Labels n)
    (q : Cell n) : Prop :=
  if j < 2*r+1 then
    GuardReplay.region r (t 0) t L.1 j q ∨
      ((L.2.symm q.1).val < m ∧ (L.1.2.symm q.2).val < t r)
  else (L.2.symm q.1).val < g ∧ L.1.2 0 = q.2

def batch (r : ℕ) (t : ℕ → ℕ) (m : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ)
    (z : Noise n d) (j : ℕ) (L : Labels n) :=
  capped ask B j (run (capped ask B) (sim r t m (L,z)) j)

def labelBad (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ) :
    Finset (PairBase.World n d) :=
  univ.filter fun w => ∃ j : Fin (2*r+2), ∃ q ∈ batch r t m ask B w.2 j w.1,
    rowcol r t m g j w.1 q

def noiseBad (r : ℕ) (t : ℕ → ℕ) (m : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ) :
    Finset (PairBase.World n d) :=
  univ.filter fun w => ∃ j : Fin (2*r+1), ∃ q ∈ batch r t m ask B w.2 j w.1,
    q.2 = term w.1 ∧ w.2 q = 0

def badWorlds (r : ℕ) (t : ℕ → ℕ) (m g : ℕ) (ask : Rule (Cell n) ℚ) (B : ℕ) :
    Finset (PairBase.World n d) := labelBad r t m g ask B ∪ noiseBad r t m ask B

#print axioms same_trace_F
end
end Paper01.PairAdaptive
