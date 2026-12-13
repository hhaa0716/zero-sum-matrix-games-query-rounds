import J5Execute
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open BinaryReduction.WholeWindow
variable {X : Type} (R : Direct.Plan n b X)

def listAsk (A : Board n) (j : ℕ) := (R.ask A j).toList

theorem exactCausal : Causal (fun _ => True) (listAsk R) R.out b := by
  have lift (A B : Board n) (j : ℕ)
      (h : Paper01.Upper.CausalCompiler.agree (listAsk R) A B j) :
      Direct.agree R.ask A B j := by
    intro i hi c hc
    exact h i hi c (mem_toList.mpr hc)
  constructor
  · intro A B _ _ j hj eq
    unfold listAsk
    rw [R.step j hj A B (lift A B j eq)]
  · intro A B _ _ eq
    exact R.obs A B (lift A B b eq)

theorem cache : ∃ (Q : Rule (BinaryReduction.FrontTwoBatch.Cell n) ℚ) (out : Transcript (BinaryReduction.FrontTwoBatch.Cell n) ℚ → X),
    ∀ A : Board n, let tr := Paper01.Adaptive.run Q (fun _ => A) b
                   (addresses tr).card = queryCount tr ∧
                   queryCount tr ≤ Direct.paid R.ask A b ∧ out tr = R.out A := by
  let deflt := R.out (fun _ => 0)
  have c := exactCausal R
  have cc := cached_causal c
  refine ⟨queryRule (fun _ => True) (cached (listAsk R)),
    readOutput deflt (fun _ => True) (cached (listAsk R)) R.out b,fun A =>
    ⟨Unified.distinct c A trivial,?_,compiled_output cc A trivial _⟩⟩
  rw [compiled_cost cc A trivial]
  exact (sum_le_sum (s:=range b) fun j _ => cached_batch_le (listAsk R) A j).trans_eq
    (sum_congr rfl fun _ _ => length_toList _)

variable [NeZero n]

def billAll (S : Screen n T K) (N : ℕ) := T*billRate S N

theorem realized {u : Team n} (S : Screen n T K) (g : Tickets J T K N u) :
    ∃ (Q : Rule (BinaryReduction.FrontTwoBatch.Cell n) ℚ) (out : Transcript (BinaryReduction.FrontTwoBatch.Cell n) ℚ → View n T K),
    ∀ A : Board n, let tr := Paper01.Adaptive.run Q (fun _ => A) (T*rate S)
                   let x := machine g (timeline S J A)
                   (addresses tr).card = queryCount tr ∧ (queryCount tr:ℝ) ≤ billAll S N ∧
                   out tr = (x,actual T A x) := by
  obtain ⟨r,cap,correct⟩ := execute S _ g.property.choose_spec.1 (fun _ _ => 0)
  obtain ⟨Q,out,h⟩ := cache r
  refine ⟨Q,out,fun A => ⟨(h A).1,(Nat.cast_le.mpr (h A).2.1).trans (cap A),?_⟩⟩
  exact (h A).2.2.trans (correct A rfl (by funext i; simp [actual,wages,start]))

#print axioms cache
#print axioms realized
end
end Review.Engine.Paired