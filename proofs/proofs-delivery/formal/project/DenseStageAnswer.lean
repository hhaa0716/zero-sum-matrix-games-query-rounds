import DenseStage

/-! Capped threshold trial for the dense algorithm. The first infeasible
set returns a row certificate, excessive marks stop before reading that batch,
and T feasible steps return the explicitly computed inverse-weighted mixture. -/
namespace Paper01.Upper.DenseStageAnswer
open Finset DenseStage DenseRun
open scoped Classical
noncomputable section

variable {n N k : ℕ}
abbrev Reply (n : ℕ) := Sum (Fin n → ℝ) (Fin n → ℝ)

def survey (A : Matrix n) (initial : Set (Fin n)) (v δ : ℝ) (K : ℕ) : Prop :=
  ∀ y, DenseRun.feasible A initial (v+δ) y →
    (univ.filter (fun i => v+3*δ < DTdot y (A i))).card ≤ K

def highRows (d : Local n) (v δ : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => v+4*δ < d.est i)

theorem cap_at_step [NeZero n] (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L m K t : ℕ) (hδ : 0≤δ) (pre : survey A initial v δ K)
    (feas : (RestrictedSolve.feasible A (branchRows A initial tape v δ L t) v).Nonempty)
    (good : SampleGood A (branchRows A initial tape v δ L t) tape v δ L m t) :
    (highRows (atStep A initial tape v δ L t) v δ).card ≤ K := by
  let d := atStep A initial tape v δ L t
  have spec := local_opt A _ tape v δ L t hδ feas
  have inc : initial ⊆ branchRows A initial tape v δ L t := by
    simpa only [branchRows] using rows_mono A initial tape v δ L (Nat.zero_le t)
  apply le_trans (card_le_card ?_) (pre d.opt.columns ⟨spec.1.1,fun i hi => spec.1.2 i (inc hi)⟩)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have ha := (abs_le.mp (good.estimate i)).2
  have hhigh : v+4*δ < d.est i := (mem_filter.mp hi).2
  change _ < DTdot d.opt.columns (A i)
  change d.est i - DTdot d.opt.columns (A i) ≤ δ at ha
  linarith

/-- Reads no marks after exceeding their budget. After the T-th update,
the final known-row LP is checked before constructing the column output. -/
def loop (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v δ : ℝ) (L K : ℕ) : ℕ → ℕ → Option (Reply n)
  | 0, t =>
    let B := branchRows A initial tape v δ L t
    if (RestrictedSolve.feasible A B v).Nonempty then some (.inr (colAnswer A initial tape v δ L t))
    else (RowSelector.rowPick A B v).map Sum.inl
  | fuel+1, t =>
    let B := branchRows A initial tape v δ L t
    if (RestrictedSolve.feasible A B v).Nonempty then
      if (highRows (atStep A initial tape v δ L t) v δ).card ≤ K then
        loop A initial tape v δ L K fuel (t+1)
      else none
    else (RowSelector.rowPick A B v).map Sum.inl

def answer (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k) (v δ : ℝ) (L T K : ℕ) :=
  loop A initial tape v δ L K T 0

def Valid (A : Matrix n) (v e : ℝ) : Reply n → Prop
  | .inl x => Prob x ∧ ∀ j, v-e ≤ DTdot x (fun i => A i j)
  | .inr y => Prob y ∧ ∀ i, DTdot y (A i) ≤ v+e

def Sound (A : Matrix n) (v e : ℝ) (out : Option (Reply n)) : Prop :=
  ∃ r, out=some r ∧ Valid A v e r

theorem early_sound [NeZero n] (A : Matrix n) (B : Set (Fin n)) (v e : ℝ) (he : 0≤e)
    (h : ¬ (RestrictedSolve.feasible A B v).Nonempty) :
    Sound A v e ((RowSelector.rowPick A B v).map Sum.inl) := by
  obtain ⟨x,hx,hp,_,hv⟩ := RowSelector.early_row A B v h
  exact ⟨.inl x,by simp [hx], hp, fun j => by linarith [hv j]⟩

theorem answer_sound [NeZero n] (A : Matrix n) (initial : Set (Fin n)) (tape : Tape n N k)
    (v e a : ℝ) (he : 0<e) (ha : 0<a) (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (K : ℕ) :
    let δ := e/16
    let C := 8/a
    let T := ⌈Real.sqrt (2*C/e)⌉₊
    let L := potentialDepth n
    let m := clippingExponent n a
    let S := branchRows A initial tape v δ L
    survey A initial v δ K → (∀ t<T, (RestrictedSolve.feasible A (S t) v).Nonempty →
      SampleGood A (S t) tape v δ L m t) → Sound A v e (answer A initial tape v δ L T K) := by
  intro δ C T L m S pre good
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have go (fuel t : ℕ) (endAt : t+fuel=T) :
      Sound A v e (loop A initial tape v δ L K fuel t) := by
    induction fuel generalizing t with
    | zero =>
      have ht : t=T := by omega
      subst t
      by_cases hf : (RestrictedSolve.feasible A (S T) v).Nonempty
      · rw [loop, if_pos hf]
        refine ⟨_,rfl,?_⟩
        apply feasible_output A initial tape v e a he ha hA hf
        intro u hu
        obtain ⟨p,hp⟩ := hf
        exact good u hu ⟨p,hp.1,fun i hi => hp.2 i (rows_mono A initial tape v δ L hu.le hi)⟩
      · rw [loop,if_neg hf]
        exact early_sound A (S T) v e he.le hf
    | succ fuel ih =>
      by_cases hf : (RestrictedSolve.feasible A (S t) v).Nonempty
      · have hc := cap_at_step A initial tape v δ L m K t hδ pre hf (good t (by omega) hf)
        rw [loop,if_pos hf,if_pos hc]
        exact ih (t+1) (by omega)
      · rw [loop, if_neg hf]
        exact early_sound A (S t) v e he.le hf
  exact go T 0 (Nat.zero_add _)

#print axioms answer_sound
#print axioms cap_at_step
end
end Paper01.Upper.DenseStageAnswer
