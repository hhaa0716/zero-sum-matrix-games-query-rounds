import FrontProbe

/-! A two-batch history-only implementation of parallel trials. A policy
receives only the cells paid for by its probes and by its empirical support
scans. Its state can retain all earlier answers. The theorem checks simulated
state, batch count, and paid entries simultaneously on every tape. -/
namespace BinaryReduction.FrontTwoBatch

open Finset Paper01.Adaptive Paper01.Upper.CausalCompiler
noncomputable section

abbrev Board (n : ℕ) := Cell n → ℚ

def masked {n : ℕ} (U : Finset (Cell n)) (A : Board n) : Board n :=
  fun p => if p ∈ U then A p else 0

@[simp] theorem masked_mem {n : ℕ} {U : Finset (Cell n)} {A : Board n} {p : Cell n}
    (h : p ∈ U) : masked U A p = A p := if_pos h

theorem masked_congr {n : ℕ} {U : Finset (Cell n)} {A B : Board n}
    (h : ∀ p ∈ U, A p = B p) : masked U A = masked U B := by
  funext p
  by_cases hp : p ∈ U <;> simp [masked, hp, h]

/-- The tape can be closed over when the policy is built. Its first and
second address sets depend on the state available before their batches. -/
structure Policy (n g d l k : ℕ) (S M : Type) where
  initial : S
  probes : ℕ → S → Fin g → Probe n d l
  middle : ℕ → S → Board n → M
  empirical : ℕ → M → Fin g → Emp n k
  advance : ℕ → M → Board n → S

variable {n g d l k : ℕ} {S M : Type} (P : Policy n g d l k S M)

def firstView (A : Board n) (t : ℕ) (s : S) : M :=
  P.middle t s (masked (firstCells (P.probes t s)) A)

def advanceState (A : Board n) (t : ℕ) (s : S) : S :=
  let m := firstView P A t s
  P.advance t m (masked (secondCells (P.empirical t m)) A)

def state (A : Board n) : ℕ → S
  | 0 => P.initial
  | t+1 => advanceState P A t (state A t)

def mid (A : Board n) (t : ℕ) : M := firstView P A t (state P A t)

def cells (A : Board n) (u : ℕ) : Finset (Cell n) :=
  let t := u/2
  if u%2 = 0 then firstCells (P.probes t (state P A t))
  else secondCells (P.empirical t (mid P A t))

@[simp] theorem cells_even (A : Board n) (t : ℕ) :
    cells P A (2*t) = firstCells (P.probes t (state P A t)) := by simp [cells]

@[simp] theorem cells_odd (A : Board n) (t : ℕ) :
    cells P A (2*t+1) = secondCells (P.empirical t (mid P A t)) := by
  rw [cells, show (2*t+1)/2=t by omega, show (2*t+1)%2=1 by omega]
  simp

private theorem agrees_at {A B : Board n} {u j : ℕ}
    (h : agree (CrossOracleCompiler.plan (cells P)) A B u) (hj : j<u) :
    ∀ p ∈ cells P A j, A p = B p := by
  intro p hp
  exact h j hj p (by simpa only [CrossOracleCompiler.plan, mem_toList] using hp)

private theorem mid_eq {A B : Board n} {u t : ℕ}
    (h : agree (CrossOracleCompiler.plan (cells P)) A B u) (ht : 2*t<u)
    (hs : state P A t = state P B t) : mid P A t = mid P B t := by
  have hm := agrees_at P h ht
  rw [cells_even] at hm
  unfold mid firstView
  rw [← hs, masked_congr hm]

theorem state_eq {A B : Board n} {u : ℕ}
    (h : agree (CrossOracleCompiler.plan (cells P)) A B u) (t : ℕ) (ht : 2*t≤u) :
    state P A t = state P B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hm := mid_eq P h (by omega : 2*t<u) (ih (by omega))
    have hv := agrees_at P h (by omega : 2*t+1<u)
    rw [cells_odd] at hv
    change P.advance t (mid P A t) (masked (secondCells (P.empirical t (mid P A t))) A) =
      P.advance t (mid P B t) (masked (secondCells (P.empirical t (mid P B t))) B)
    rw [← hm]
    exact congrArg (P.advance t (mid P A t)) (masked_congr hv)

theorem causal (T : ℕ) : Causal (fun _ => True)
    (CrossOracleCompiler.plan (cells P)) (fun A => state P A T) (2*T) := by
  constructor
  · intro A B _ _ u _ past
    let t := u/2
    have ht : 2*t≤u := by dsimp [t]; omega
    have hstate := state_eq P past t ht
    by_cases hpar : u%2=0
    · have hu : u=2*t := by dsimp [t]; omega
      simp only [CrossOracleCompiler.plan, hu, cells_even, hstate]
    · have hu : u=2*t+1 := by dsimp [t]; omega
      have hmid := mid_eq P past (by omega : 2*t<u) hstate
      simp only [CrossOracleCompiler.plan, hu, cells_odd, hmid]
  · intro A B _ _ past
    exact state_eq P past T (le_refl _)

def budget (n g d l k T : ℕ) : ℕ :=
  min (n^2) (T*g*(2*n*d+l*l+2*n*k))

theorem affordable (A : Board n) (T : ℕ) :
    ((range (2*T)).biUnion (cells P A)).card ≤ budget n g d l k T := by
  apply le_min
  · simpa [Cell, pow_two] using card_le_univ ((range (2*T)).biUnion (cells P A))
  let roundPair (t : ℕ) := cells P A (2*t) ∪ cells P A (2*t+1)
  have cover : (range (2*T)).biUnion (cells P A) ⊆ (range T).biUnion roundPair := by
    intro p hp
    obtain ⟨j, hj, hit⟩ := mem_biUnion.mp hp
    have hj' := mem_range.mp hj
    refine mem_biUnion.mpr ⟨j/2, mem_range.mpr (by omega), ?_⟩
    unfold roundPair
    by_cases he : j%2=0
    · exact mem_union_left _ (by simpa only [show 2*(j/2)=j by omega] using hit)
    · exact mem_union_right _ (by simpa only [show 2*(j/2)+1=j by omega] using hit)
  have point (t : ℕ) (_ : t∈range T) : (roundPair t).card ≤ g*(2*n*d+l*l+2*n*k) := by
    unfold roundPair
    rw [cells_even, cells_odd, Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add (firstCells_card _) (secondCells_card _))
  have bound := card_biUnion_le_card_mul (range T) roundPair _ point
  exact (card_le_card cover).trans (by simpa only [card_range, Nat.mul_assoc] using bound)

private def cachedPlan :=
  Paper01.Upper.CachedCompiler.cached (CrossOracleCompiler.plan (cells P))

def ask : Rule (Cell n) ℚ := queryRule (fun _ => True) (cachedPlan P)

def decode (T : ℕ) : Transcript (Cell n) ℚ → S :=
  readOutput P.initial (fun _ => True) (cachedPlan P) (fun A => state P A T) (2*T)

theorem paid_eq (T : ℕ) (A : Board n) :
    queryCount (run (ask P) (fun _ => A) (2*T)) =
      ((range (2*T)).biUnion (cells P A)).card := by
  have h := Paper01.Upper.CachedCompiler.cached_causal (causal P T)
  exact (compiled_cost h A trivial).trans
    ((Paper01.Upper.CachedCompiler.cached_count _ A _).trans
      (congrArg Finset.card (CrossOracleCompiler.seen_plan _ A _)))

/-- One actual transcript-only rule, valid for every oracle. The replay
identity and budget both hold unconditionally, even on unlucky samples. -/
theorem actual_run (T : ℕ) (A : Board n) :
    let tr := run (ask P) (fun _ => A) (2*T)
    tr.length = 2*T ∧ queryCount tr ≤ budget n g d l k T ∧
      decode P T tr = state P A T := by
  exact ⟨run_length .., (paid_eq P T A).le.trans (affordable P A T),
    compiled_output (Paper01.Upper.CachedCompiler.cached_causal (causal P T)) A trivial P.initial⟩

#print axioms actual_run
end
end BinaryReduction.FrontTwoBatch
