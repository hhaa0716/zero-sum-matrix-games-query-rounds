import GroupedStageAnswer
import GroupedPrefix

/-! The paper's early-exit policy, evaluated on the same sampled path as
the padded analysis. No rounds after the first infeasible known-row LP
are needed to select its certificate. The count-H abort is never taken
on a good prefix before this LP exit. -/

namespace Paper01.Upper.GroupedEarlyExit

open Finset DenseStage DenseRun GroupedTrial GroupMarks
open scoped Classical
noncomputable section

variable {n N k : ℕ} [NeZero n]

def Safe (A : Matrix n) (st : GroupedPrefix.State n N k) (T H : ℕ)
    (v δ : ℝ) (L t : ℕ) : Prop :=
  ∀ i, tally (marks (data A st.tape st.draws T v δ L) v δ) t i < H

theorem before_loss (hn : 1<n) (A : Matrix n) (st : GroupedPrefix.State n N k)
    (T u : ℕ) (hT : 0<T) (hu : u≤T) (v δ a : ℝ) (hδ : 0≤δ) (ha : 0<a) (L m : ℕ)
    (pref : GroupedPrefix.validPrefix A st T (⌈1/a⌉₊+1) v δ ((n:ℝ)^(-a)/(T:ℝ)) L m u)
    (prior : ∀ t < u, (RestrictedSolve.feasible A (rows st.tape st.draws T t) v).Nonempty) :
    ∀ t ≤ u, Safe A st T (⌈1/a⌉₊+1) v δ L t := by
  let d := data A st.tape st.draws T v δ L
  let M := marks d v δ
  apply (GroupedCutoff.finite_prefix_from_estimates_until (v := v) (δ := δ) hn hT hu ha M
    (fun t i => DTdot (d t).opt.columns (A i)) (fun t => (d t).est) ?_ ?_ ?_).1
  · intro t ht _ h hh
    have opt := local_opt A _ st.tape v δ L t hδ (prior t ht)
    apply (pref t ht).1 ⟨h,hh⟩ _ opt.1.1.1 opt.1.1.2
    exact fun i hi => opt.1.2 i (Or.inl ⟨t,le_rfl,ht.trans_le hu,h,hi⟩)
  · intro t ht i
    have est : |(d t).est i - DTdot (d t).opt.columns (A i)| ≤ δ :=
      ((pref t ht).2 (prior t ht)).estimate i
    linarith [(abs_le.mp est).2]
  · exact fun _ _ _ hi => (mem_filter.mp hi).2

def loop (A : Matrix n) (st : GroupedPrefix.State n N k) (T H : ℕ) (v δ : ℝ) (L : ℕ) :
    ℕ → ℕ → Option (DenseStageAnswer.Reply n)
  | 0, _ => GroupedStageAnswer.pathReply A st.tape st.draws v δ L T
  | fuel+1, t =>
    let B := rows st.tape st.draws T t
    if (RestrictedSolve.feasible A B v).Nonempty then
      if Safe A st T H v δ L (t+1) then loop A st T H v δ L fuel (t+1) else none
    else (RowSelector.rowPick A B v).map Sum.inl

theorem loop_sound (hn : 1<n) (A : Matrix n) (st : GroupedPrefix.State n N k)
    (T : ℕ) (hT : 0<T) (v e a δ : ℝ) (he : 0≤e) (ha : 0<a) (hδ : 0<δ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (scale : 5*δ + ((⌈1/a⌉₊+1:ℕ):ℝ)*((8/a)+3*T*δ)/(T:ℝ)^2 ≤ e)
    (pref : GroupedPrefix.validPrefix A st T (⌈1/a⌉₊+1) v δ ((n:ℝ)^(-a)/(T:ℝ))
      (potentialDepth n) (clippingExponent n a) T) :
    DenseStageAnswer.Sound A v e (loop A st T (⌈1/a⌉₊+1) v δ (potentialDepth n) T 0) := by
  let H := ⌈1/a⌉₊+1
  let L := potentialDepth n
  let m := clippingExponent n a
  have go (fuel t : ℕ) (endAt : t+fuel=T) :
      DenseStageAnswer.Sound A v e (loop A st T H v δ L fuel t) := by
    induction fuel generalizing t with
    | zero =>
      apply GroupedStageAnswer.pathReply_sound hn A st.tape st.draws T hT v e a δ he ha hδ hA scale
      · exact fun j hj => (pref j hj).2
      · exact fun _ j hj _ h => (pref j hj).1 h
    | succ fuel ih =>
      let B := rows st.tape st.draws T
      by_cases hf : (RestrictedSolve.feasible A (B t) v).Nonempty
      · have ht : t+1 ≤ T := by omega
        have pr (j : ℕ) (hj : j < t+1) : (RestrictedSolve.feasible A (B j) v).Nonempty := by
          obtain ⟨z,hz⟩ := hf
          exact ⟨z,hz.1,fun i hi => hz.2 i (GroupedTrial.rows_mono st.tape st.draws T (by omega) hi)⟩
        have safe := before_loss hn A st T (t+1) hT ht v δ a hδ.le ha L m
          (fun j hj => pref j (hj.trans_le ht)) pr (t+1) le_rfl
        change (RestrictedSolve.feasible A (rows st.tape st.draws T t) v).Nonempty at hf
        change Safe A st T H v δ L (t+1) at safe
        simp only [loop]
        rw [if_pos hf, if_pos safe]
        exact ih (t+1) (by omega)
      · change ¬(RestrictedSolve.feasible A (rows st.tape st.draws T t) v).Nonempty at hf
        simp only [loop]
        rw [if_neg hf]
        exact DenseStageAnswer.early_sound A (B t) v e he hf
  exact go T 0 (Nat.zero_add _)

#print axioms before_loss
#print axioms loop_sound
end
end Paper01.Upper.GroupedEarlyExit
