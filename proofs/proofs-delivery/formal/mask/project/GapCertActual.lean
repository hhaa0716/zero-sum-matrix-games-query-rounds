import GapCertQueries
import AdaptiveTranscript

/-! Send one additional batch to the original scalar entry oracle. The real-valued
decoder can be used with rational answers by converting each observed entry. -/
namespace Paper01.GapCertActual
open Finset GapCertQueries
noncomputable section
variable {n k : ℕ} {K : Type*}
abbrev Cell (n : ℕ) := Fin n × Fin n

def ask (S : Finset (Cell n)) : Adaptive.Rule (Cell n) K :=
  fun _ _ => S.toList

def runOne (S : Finset (Cell n)) (A : Cell n → K) : Adaptive.Transcript (Cell n) K :=
  Adaptive.run (ask S) (fun _ => A) 1

theorem charge (S : Finset (Cell n)) (A : Cell n → K) :
    (runOne S A).length = 1 ∧ Adaptive.queryCount (runOne S A) = S.card := by
  simp [runOne,Adaptive.run,Adaptive.queryCount,ask]

def reconstruct (I J : Finset (Fin n)) (f : K → ℝ)
    (old : {z // z ∈ I ×ˢ J} → K) (tr : Adaptive.Transcript (Cell n) K)
    (i j : Fin n) : ℝ :=
  if h : (i,j) ∈ I ×ˢ J then f (old ⟨(i,j),h⟩)
  else ((tr.flatten.lookup (i,j)).map f).getD 0

theorem recovered (I J : Finset (Fin n)) (rT rA cT cA : Fin k → Fin n)
    (f : K → ℝ) (A : Cell n → K) (i j : Fin n)
    (h : (i,j) ∈ known I J rT rA cT cA) :
    reconstruct I J f (fun z => A z.val) (runOne (fresh I J rT rA cT cA) A) i j =
      f (A (i,j)) := by
  unfold reconstruct
  split
  · rfl
  · rename_i hn
    have hs := (Finset.mem_union.mp h).resolve_left hn
    have m : (i,j) ∈ (fresh I J rT rA cT cA).toList := mem_toList.mpr hs
    simp only [runOne,Adaptive.run,ask,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [List.lookup_graph A m]
    rfl

/-- The core is cached. All other readings are in one ordinary Adaptive batch,
and decoding both vectors from its list of actual replies agrees with the ideal formulas. -/
theorem paid (I J : Finset (Fin n)) (p q : Fin n → ℝ) (rT rA cT cA : Fin k → Fin n)
    (f : K → ℝ) (A : Cell n → K) :
    let S := fresh I J rT rA cT cA
    let tr := runOne S A
    let D := reconstruct I J f (fun z => A z.val) tr
    let M := fun i j => f (A (i,j))
    tr.length = 1 ∧ Adaptive.queryCount tr ≤ 4*n*k ∧
      est D I J q cT cA = est M I J q cT cA ∧
      est (fun j i => D i j) J I p rT rA = est (fun j i => M i j) J I p rT rA := by
  dsimp only
  have cost := charge (fresh I J rT rA cT cA) A
  refine ⟨cost.1,cost.2.le.trans (square_cost _ _ _ _ _ _),?_⟩
  exact transcript_congr _ _ _ _ _ _ _ _ _ _ (recovered I J rT rA cT cA f A)

#print axioms paid
end
end Paper01.GapCertActual
