import Mathlib.Tactic

/-! Summation over the possible transcripts of a finite experiment. -/
namespace Paper01.NearSampling
open Finset
open scoped Classical

theorem keyed_count {W K : Type*} [Fintype W] [Fintype K] [DecidableEq K]
    (key : W → K) (E : W → Prop) [DecidablePred E] (p : ℝ)
    (bound : ∀ u, ((univ.filter (fun w => key w = key u ∧ E w)).card : ℝ) ≤
      (univ.filter (fun w => key w = key u)).card * p) :
    ((univ.filter E).card : ℝ) ≤ p * Fintype.card W := by
  classical
  let ev := univ.filter E
  let f (b : K) := univ.filter (fun w => key w = b)
  let g (b : K) := ev.filter (fun w => key w = b)
  have one (b : K) : ((g b).card : ℝ) ≤ (f b).card * p := by
    by_cases ex : ∃ u, key u = b
    · obtain ⟨u,rfl⟩ := ex
      have eq : g (key u) = univ.filter (fun w => key w = key u ∧ E w) := by
        ext w
        simp [g, ev, and_comm]
      rw [eq]
      exact bound u
    · have ef : f b = ∅ := by ext w; simpa [f] using (fun h => ex ⟨w,h⟩)
      have eg : g b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w h
        exact ex ⟨w,(mem_filter.mp h).2⟩
      simp [ef,eg]
  have hf : ∑ b, (f b).card = Fintype.card W := by
    simpa [f] using (sum_card_fiberwise_eq_card_filter (s := (univ : Finset W))
      (t := (univ : Finset K)) (g := key))
  have hg : ∑ b, (g b).card = ev.card := by
    simpa [g] using (sum_card_fiberwise_eq_card_filter (s := ev)
      (t := (univ : Finset K)) (g := key))
  have hf' : ∑ b, ((f b).card : ℝ) = Fintype.card W := by exact_mod_cast hf
  have hg' : ∑ b, ((g b).card : ℝ) = ev.card := by exact_mod_cast hg
  have total := sum_le_sum (s := (univ : Finset K)) (fun b _ => one b)
  rw [←sum_mul,hf',hg',mul_comm] at total
  exact total

#print axioms keyed_count
end Paper01.NearSampling
