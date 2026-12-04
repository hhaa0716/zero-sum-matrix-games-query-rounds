import CrossExplicitCompiler
import ZeroError
import SingleLog.Parameters

/-! The full-read branch in Theorem B(i'). Unlike an ideal full-information
solver supplied as a hypothesis, this is an actual one-batch transcript
rule, with a decoder defined even on incomplete records. -/
namespace Paper01.SingleLog.ExactBranch
open Paper01.Adaptive Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.CrossOracleCompiler BinaryReduction.CrossExplicitCompiler
open Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError Finset
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Report (n : ℕ) := ℝ × Mix (Fin n) × Mix (Fin n)

def boardPay {n : ℕ} (A : Cell n → ℚ) (i j : Fin n) : ℝ := A (i,j)

def fullCells {n : ℕ} (_ : Cell n → ℚ) (_ : ℕ) : Finset (Cell n) := univ

def fullAnswer {n : ℕ} [NeZero n] (A : Cell n → ℚ) : Report n :=
  (gameValue (boardPay A), fallback (boardPay A))

private theorem causal (n : ℕ) [NeZero n] :
    Causal (fun _ => True) (plan (fullCells (n:=n))) fullAnswer 1 := by
  constructor
  · intros
    rfl
  · intro A B _ _ hg
    have eq : A = B := by
      funext c
      apply (agree_iff ..).1 hg c
      simp [seen, plan, fullCells]
    rw [eq]

def fullAsk (n : ℕ) : Rule (Cell n) ℚ := rule 0 fullCells (n*n)
def fullDecode (n : ℕ) [NeZero n] : Transcript (Cell n) ℚ → Report n := read 0 fullAnswer

/-- A single input-independent rule and transcript-only decoder, correct
for every rational matrix. Their first batch is charged by the original
query-count definition, including repeated entries if any. -/
theorem actual_full_batch (n : ℕ) [NeZero n] (A : Cell n → ℚ) :
    let tr := run (fullAsk n) (fun _ => A) 1
    let out := fullDecode n tr
    tr.length = 1 ∧ queryCount tr ≤ n*n ∧ out.1 = gameValue (boardPay A) ∧
      fullGap (boardPay A) out.2.1 out.2.2 ≤ 0 := by
  have h := explicit_run (causal n) 0 (n*n) A
  have ha : ((range 1).biUnion (fullCells A)).card ≤ n*n := by
    simpa using card_le_univ ((range 1).biUnion (fullCells A))
  refine ⟨h.1,h.2.1,?_⟩
  change (read (0:ℚ) fullAnswer _).1 = _ ∧ _
  change (read (0:ℚ) fullAnswer _).1 = _ ∧
    fullGap _ (read (0:ℚ) fullAnswer _).2.1 (read (0:ℚ) fullAnswer _).2.2 ≤ 0
  simp only [fullAsk]
  rw [h.2.2 ha]
  exact ⟨rfl, fallback_gap _⟩

/-- The promised single-log payment, for the *actual* full-table protocol
on both dimension cutoffs of the specialist algorithm. -/
theorem single_log_full_branch (n T : ℕ) [NeZero n] (δ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hδ₂ : δ ≤ 2)
    (hfull : n ≤ T ∨ n ≤ Parameters.compression n T δ) (A : Cell n → ℚ) :
    let tr := run (fullAsk n) (fun _ => A) 1
    let out := fullDecode n tr
    tr.length ≤ 2*T-1 ∧
      (queryCount tr : ℝ)*δ^2 ≤ 26640*n*T^2*Real.log (2*(n:ℝ)) ∧
      out.1 = gameValue (boardPay A) ∧ fullGap (boardPay A) out.2.1 out.2.2 ≤ 0 := by
  obtain ⟨len,cost,hv,hgap⟩ := actual_full_batch n A
  refine ⟨by omega, ?_, hv, hgap⟩
  have cardCap := Parameters.cap_full_read hfull
  have cost' : queryCount (run (fullAsk n) (fun _ => A) 1) ≤ Parameters.cap n T δ :=
    cardCap ▸ cost
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cost') (sq_nonneg δ)).trans
    (Parameters.cap_bound (Nat.pos_of_ne_zero (NeZero.ne n)) hT hδ hδ₂)

/-- The two joint-output tests, evaluated on the same transcript. -/
def jointGood {n : ℕ} [NeZero n] (A : Cell n → ℚ) (s : ℝ) (out : Report n) : Prop :=
  |out.1-gameValue (boardPay A)| ≤ s/2 ∧ fullGap (boardPay A) out.2.1 out.2.2 ≤ s

private theorem full_joint_paid {n T : ℕ} [NeZero n] {δ s : ℝ} (hs : 0 ≤ s)
    (hfull : n ≤ T ∨ n ≤ Parameters.compression n T δ) (A : Cell n → ℚ) :
    let tr := run (fullAsk n) (fun _ => A) 1
    queryCount tr ≤ Parameters.cap n T δ ∧ jointGood A s (fullDecode n tr) := by
  obtain ⟨_,hc,hv,hgap⟩ := actual_full_batch n A
  refine ⟨by simpa only [Parameters.cap_full_read hfull] using hc, ?_, hgap.trans hs⟩
  rw [hv, sub_self, abs_zero]
  positivity

/-- The actual classical-scale branch, with its printed precision and
dimension dependence. The full-table cutoff is tested before queries. -/
theorem classical_joint (n : ℕ) [NeZero n] {s γ : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hγ : 0<γ) (hγ1 : γ≤1)
    (hfull : n ≤ Parameters.classicalStages s γ ∨
      n ≤ Parameters.compression n (Parameters.classicalStages s γ)
        (Parameters.excess s (Parameters.classicalStages s γ))) :
    ∀ A : Cell n → ℚ, let tr := run (fullAsk n) (fun _ => A) 1
      tr.length = 1 ∧
      (queryCount tr : ℝ) ≤ 426240*n*Real.log (2*(n:ℝ))/(γ^2*s^2) ∧
      jointGood A s (fullDecode n tr) := by
  intro A
  have h := full_joint_paid hs.le hfull A
  exact ⟨(actual_full_batch n A).1, (Nat.cast_le.mpr h.1).trans
    (Parameters.classical_cap (Nat.pos_of_ne_zero (NeZero.ne n)) hs hs1 hγ hγ1), h.2⟩

theorem window_joint (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hfull : n ≤ Parameters.windowStages s ∨
      n ≤ Parameters.compression n (Parameters.windowStages s)
        (Parameters.excess s (Parameters.windowStages s))) :
    ∀ A : Cell n → ℚ, let tr := run (fullAsk n) (fun _ => A) 1
      tr.length = 1 ∧
      (queryCount tr : ℝ) ≤ 426240*n*Real.log (2*(n:ℝ))/s^4 ∧
      jointGood A s (fullDecode n tr) := by
  intro A
  have h := full_joint_paid hs.le hfull A
  exact ⟨(actual_full_batch n A).1, (Nat.cast_le.mpr h.1).trans
    (Parameters.window_cap (Nat.pos_of_ne_zero (NeZero.ne n)) hs hs1), h.2⟩

#print axioms actual_full_batch
#print axioms single_log_full_branch
#print axioms classical_joint
#print axioms window_joint
end
end Paper01.SingleLog.ExactBranch
