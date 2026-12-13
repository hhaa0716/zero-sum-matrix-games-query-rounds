import PaperExternalStage

/-!
Pathwise costs for the raw Lemma 7 implementation. The common query
for paired and designated entries counts as exactly one batch. Overlap
between the two sets can only lower the number of distinct requests.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n K T : ℕ} {W : ℝ} {Y : Type}

def designatedCharge (L : List (Frame Y n T K W)) (D : Team n) : ℕ :=
  (L.map fun e => (e.obs.screen D).card).sum

def externalCharge (L : List (Frame Y n T K W)) : ℕ :=
  rawCharge (L.flatMap fun e => e.own)

/-- Every item on the bill refers to the actual, possibly stopped, log.
There is no hypothesis on how many queries the external rule issues. -/
structure Spent (j N r : ℕ) (D : Team n) (L : List (Frame Y n T K W)) : Prop where
  shared : (L.flatMap fun e => e.raw D).length =
    (L.flatMap fun e => e.obs.stage).length + L.length + (L.flatMap fun e => e.own).length
  external : (L.flatMap fun e => e.own).length ≤ j * r
  batches : (L.flatMap fun e => e.raw D).length ≤ j * (4096 + 1 + r)
  designated : designatedCharge L D ≤ j * (samples W T * D.card)
  queries : (rawCharge (L.flatMap fun e => e.raw D) : ℝ) ≤
    j * (Engine.stageCost n T K (2*N) + K) + designatedCharge L D + externalCharge L

theorem spent_of_checked (j N r : ℕ) (D : Team n) (L : List (Frame Y n T K W))
    (h : L.length ≤ j) (hc : ∀ e ∈ L, e.checked N r D) :
    Spent j N r D L := by
  induction L generalizing j with
  | nil =>
    constructor <;> simp [rawCharge, designatedCharge, externalCharge, Engine.stageCost]
    positivity
  | cons e L ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      obtain ⟨_, _, _, _, _, stage, cost, screen, pair, batch, own⟩ :=
        hc e List.mem_cons_self
      obtain ⟨shared, ext, batches, des, queries⟩ :=
        ih j (Nat.le_of_succ_le_succ h) (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      have cap : ((e.obs.batch D).card : ℝ) ≤ ((e.obs.screen D).card : ℝ) + K := by
        exact_mod_cast batch.trans (Nat.add_le_add_left pair _)
      constructor
      · simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [Frame.raw, List.length_append, List.length_cons]
        omega
      · rw [List.flatMap_cons, List.length_append, Nat.succ_mul]
        omega
      · rw [List.flatMap_cons, List.length_append, Nat.succ_mul, Frame.raw,
          List.length_append, List.length_cons]
        omega
      · rw [Nat.succ_mul]
        simp only [designatedCharge, List.map_cons, List.sum_cons] at des ⊢
        omega
      · rw [List.flatMap_cons, Frame.raw]
        simp only [externalCharge, rawCharge, designatedCharge, List.flatMap_cons,
          List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          Nat.cast_add, Nat.cast_succ] at cost queries ⊢
        linarith only [queries, cost, cap]

#check Spent.designated
#check Spent.shared
#check Spent.external
#check Spent.batches
#check Spent.queries
#check spent_of_checked
#print axioms spent_of_checked

end
end Review.Scan.OpenRule

