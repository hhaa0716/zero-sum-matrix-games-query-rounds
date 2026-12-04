import PathCollision
import TerminalCompletion

/-! Aggregate the terminal-row bound for the actual path-labeling experiment.
All counts are over independent uniform full permutations of the rows and
columns. The caller fixes the decision rule (equivalently, the private tape).
The strategy is any probability distribution selected from the transcript. -/

namespace Paper01.PathCollision

open Finset Paper01.Adaptive Paper01.Path HiddenPath.Search Lean01.UniformCompletion
open scoped BigOperators Classical

variable {n k : ℕ}

/-- At the final round only the first k row positions have been exposed. -/
private def terminalRemaining (n k : ℕ) (h : k ≤ n) :
    Remaining (rowSet n (2*k)) ≃ Fin (n-k) where
  toFun i := ⟨i.val.val-k, by
    have hn := i.val.isLt
    have hge : k ≤ i.val.val := by
      have := i.property
      simp [rowSet] at this
      omega
    omega⟩
  invFun i := ⟨⟨i.val+k, by have := i.isLt; omega⟩, by simp [rowSet]⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have := i.property
    simp [rowSet] at this
    change i.val.val-k+k = i.val.val
    omega
  right_inv i := by apply Fin.ext; simp

abbrev RowOutput (n : ℕ) := Transcript (Cell n) ℚ → Mixed (Fin n)

def simRow (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) (out : RowOutput n)
    (rounds : ℕ) (w : World n) : Mixed (Fin n) :=
  out (run ask (simulator (labels h w)) rounds)

def actualRow (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) (out : RowOutput n)
    (rounds : ℕ) (w : World n) : Mixed (Fin n) :=
  out (run ask (fun _ => oracle (labels h w) true) rounds)

private theorem simRow_on_key (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ)
    (out : RowOutput n) {rounds : ℕ} (hrd : rounds ≤ 2*k) {w v : World n}
    (hp : key (2*k) w = key (2*k) v) :
    simRow h ask out rounds w = simRow h ask out rounds v := by
  obtain ⟨hr,hc⟩ := key_eq.mp hp
  apply congrArg out
  apply same_simulated_prefix
  · intro i hi
    exact hr (i.castLE h) (by simpa [rowSet] using (hi.trans_le hrd))
  · intro j hj
    exact hc (j.castLE (by omega)) (by simpa [colSet] using (hj.trans_le hrd))

noncomputable def heavyRows (h : k+1 ≤ n) (row : World n → Mixed (Fin n))
    (a : ℝ) : Finset (World n) :=
  univ.filter (fun w => a ≤ (row w).weight (w.1 ⟨k,by omega⟩))

/-- The terminal label is still unknown at round 2k. Even though the output
strategy depends arbitrarily on all simulated replies, the probability that
it gives mass a to that label is at most 1/(a*(n-k)). -/
theorem simulated_heavy_count (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ)
    (out : RowOutput n) {rounds : ℕ} (hrd : rounds ≤ 2*k) {a : ℝ} (ha : 0 < a) :
    ((heavyRows h (simRow h ask out rounds) a).card : ℝ) * (a * (n-k : ℕ)) ≤
      Fintype.card (World n) := by
  classical
  let ev := heavyRows h (simRow h ask out rounds) a
  let fiber (p : Prefix n) :=
    univ.filter (fun w : World n => key (2*k) w = p)
  let hitFiber (p : Prefix n) := ev.filter (fun w => key (2*k) w = p)
  have localBound (p : Prefix n) :
      ((hitFiber p).card : ℝ) * (a*(n-k : ℕ)) ≤ (fiber p).card := by
    by_cases ex : ∃ w : World n, key (2*k) w = p
    · obtain ⟨v,hv⟩ := ex
      let S := rowSet n (2*k)
      let T := colSet n (2*k)
      let i : Remaining S := ⟨⟨k,by omega⟩, by simp [S,rowSet]⟩
      have memW (w : World n) :
          w ∈ wholeFiber S T v.1 v.2 ↔ key (2*k) w = p := by
        rw [← hv,key_eq]
        simp [wholeFiber,S,T]
      have eqfiber : wholeFiber S T v.1 v.2 = fiber p := by
        ext w; simpa [fiber] using memW w
      have eqhit : (wholeFiber S T v.1 v.2).filter
          (fun w => a ≤ (simRow h ask out rounds v).weight (w.1 i.val)) = hitFiber p := by
        ext w
        simp only [mem_filter, hitFiber, ev, heavyRows, mem_univ, true_and, memW]
        constructor
        · rintro ⟨hp,heavy⟩
          exact ⟨by rw [simRow_on_key h ask out hrd (hp.trans hv.symm)]; exact heavy, hp⟩
        · rintro ⟨heavy,hp⟩
          exact ⟨hp,by rw [←simRow_on_key h ask out hrd (hp.trans hv.symm)]; exact heavy⟩
      have rem : Fintype.card (Remaining S) = n-k := by
        simpa [S] using Fintype.card_congr (terminalRemaining n k (by omega))
      have fiberBound := heavy_terminal_fiber_count S T v.1 v.2 i (simRow h ask out rounds v) ha
      rw [eqhit, eqfiber, rem] at fiberBound
      exact fiberBound
    · have empty : hitFiber p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw; exact ex ⟨w,(mem_filter.mp hw).2⟩
      simp [empty]
  have totalEv : ∑ p : Prefix n, (hitFiber p).card = ev.card := by
    simpa only [hitFiber] using
      (sum_card_fiberwise_eq_card_filter (s := ev) (t := (univ : Finset (Prefix n)))
        (g := key (2*k))) |>.trans (by simp)
  have total : ∑ p : Prefix n, (fiber p).card = Fintype.card (World n) := by
    simpa only [fiber] using
      (sum_card_fiberwise_eq_card_filter (s := (univ : Finset (World n)))
        (t := (univ : Finset (Prefix n))) (g := key (2*k))) |>.trans (by simp)
  have totalEvR : ∑ p : Prefix n, ((hitFiber p).card : ℝ) = ev.card := by exact_mod_cast totalEv
  have totalR : ∑ p : Prefix n, ((fiber p).card : ℝ) = Fintype.card (World n) := by
    exact_mod_cast total
  have hs := Finset.sum_le_sum (s := (univ : Finset (Prefix n))) (fun p _ => localBound p)
  rwa [← Finset.sum_mul,totalEvR,totalR] at hs

/-- A real output can put enough mass on the hidden row only if the
simulated output already does so, or the coupled traces have collided. -/
theorem real_heavy_count_le (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ)
    (out : RowOutput n) {rounds : ℕ} (hrd : rounds ≤ 2*k) (a : ℝ) :
    (heavyRows h (actualRow h ask out rounds) a).card ≤
      (univ.biUnion (fun t : Fin rounds => badAt h ask t.val)).card +
      (heavyRows h (simRow h ask out rounds) a).card := by
  classical
  apply le_trans (Finset.card_le_card (t :=
    (univ.biUnion (fun t : Fin rounds => badAt h ask t.val)) ∪ heavyRows h (simRow h ask out rounds) a) ?_)
    (Finset.card_union_le _ _)
  intro w hw
  by_cases collision : w ∈ univ.biUnion (fun t : Fin rounds => badAt h ask t.val)
  · exact mem_union_left _ collision
  · apply mem_union_right
    have eq := run_eq_on_simulated_queries ask (simulator (labels h w))
        (fun _ => oracle (labels h w) true) rounds (by
      intro t ht q hq
      apply answer_eq_of_no_unseen _ _ _ (ht.trans_le hrd)
      intro ed
      apply collision
      exact mem_biUnion.mpr ⟨⟨t,ht⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨q,hq,ed⟩⟩⟩)
    have rowEq : simRow h ask out rounds w = actualRow h ask out rounds w := congrArg out eq
    simpa only [heavyRows, mem_filter, mem_univ, true_and, rowEq] using hw

#print axioms simulated_heavy_count
#print axioms real_heavy_count_le

end Paper01.PathCollision
