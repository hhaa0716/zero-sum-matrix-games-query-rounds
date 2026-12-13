import Batch2Pair
import IntervalSolver

/-! Deterministic decoder. It sees just the two lists of line indices and
their revealed payoff vectors. This construction also supplies both hindsight
strategies and their extremality certificates without assuming an LP oracle. -/
namespace Batch2
open Finset Paper01.Upper.IntervalSolver Paper01.GameAlternative
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]

structure Saddle (V : Fin T → I → ℝ) where
  p : Mix I
  q : Mix (Fin T)
  w : ℝ
  low : ∀ t, w ≤ E p.val (V t)
  high : ∀ i, E q.val (fun t => V t i) ≤ w

def restricted (V : Fin T → I → ℝ) : Saddle V := Classical.choice (by
  let A i t := V t i
  have ne : (stdSimplex ℝ (Fin T)).Nonempty :=
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary (Fin T))⟩
  obtain ⟨q,hq,p,hp,up,low⟩ := restricted_saddle A (stdSimplex ℝ (Fin T)) ne
    (convex_stdSimplex ℝ (Fin T)) (isCompact_stdSimplex ℝ (Fin T))
  refine ⟨⟨⟨p,hp⟩,⟨q,hq⟩,pay A q p,?_,?_⟩⟩
  · intro t
    have h := low (Pi.single t 1) (single_mem_stdSimplex ℝ t)
    rw [pay_swap A (Pi.single t 1)] at h
    simpa [A,dot_apply,Pi.single_apply,E,mul_comm] using h
  · intro i
    simpa [A,E,mul_comm] using up i)

omit [Nonempty I] [NeZero T] in
theorem Saddle.opt {V : Fin T → I → ℝ} (a : Saddle V) {p : I → ℝ} (hp : Prob p) :
    ∃ t, E p (V t) ≤ a.w := by
  by_contra! h
  have ex : ∃ t, 0 < a.q.val t := by
    by_contra! f
    have e := sum_nonpos (s:=univ) (f:=a.q.val) (fun t _ => f t)
    linarith [a.q.property.2]
  obtain ⟨t,ht⟩ := ex
  have hi := E_mono hp a.high
  rw [E_const hp,exchange p a.q.val (fun i t => V t i)] at hi
  have lo : (∑ u, a.q.val u*a.w) < ∑ u, a.q.val u*E p (V u) :=
    sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (h u).le (a.q.property.1 u))
      ⟨t,mem_univ _,mul_lt_mul_of_pos_left (h t) ht⟩
  rw [← sum_mul,a.q.property.2,one_mul] at lo
  exact (not_lt_of_ge hi) lo

omit [Nonempty I] [NeZero T] in
theorem Saddle.bounded {V : Fin T → I → ℝ} (a : Saddle V)
    (b : ∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) : a.w ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨t,e⟩ := a.opt a.p.property
  have high := E_mono a.p.property (fun i => (b t i).2)
  rw [E_const a.p.property] at high
  exact ⟨(E_nn a.p.property (fun i => (b t i).1)).trans e,(a.low t).trans high⟩

def push (u : Fin T → I) (q : Mix (Fin T)) : Mix I :=
  ⟨fun i => ∑ t, if u t = i then q.val t else 0, by
    constructor
    · exact fun i => sum_nonneg fun t _ => ite_nonneg (q.property.1 t) le_rfl
    · rw [sum_comm]
      simp [q.property.2]⟩

omit [Nonempty I] [NeZero T] in
theorem push_mean (u : Fin T → I) (q : Mix (Fin T)) (f : I → ℝ) :
    mean (push u q) f = E q.val (fun t => f (u t)) := by
  simp only [mean,push,E,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def decode (r c : Fin T → I) (V W : Fin T → I → ℝ) : State I I :=
  ⟨1-(restricted W).w,(restricted V).w,push r (restricted W).q,push c (restricted V).q⟩

theorem decode_sound (A : I → I → ℝ) {r c : Fin T → I} {V W : Fin T → I → ℝ}
    (v : ∀ t i, V t i = A i (c t)) (w : ∀ t j, W t j = 1-A (r t) j) :
    sound A (decode r c V W) := by
  constructor
  · intro j
    change 1-(restricted W).w ≤ mean (push r (restricted W).q) (fun i => A i j)
    rw [push_mean]
    have lo := (restricted W).high j
    simp only [w] at lo
    rw [E_sub,E_const (restricted W).q.property] at lo
    linarith
  · intro i
    change mean (push c (restricted V).q) (A i) ≤ (restricted V).w
    rw [push_mean]
    simpa only [v] using (restricted V).high i

omit [NeZero T] in
theorem transfer {L A : I → I → ℝ} {b : State I I} {δ e : ℝ}
    (h : sound L b) (ha : ∀ i j, L i j ≤ A i j ∧ A i j ≤ L i j + δ)
    (hw : width b + 2*δ ≤ e) :
    fullGap A b.row b.col ≤ e ∧ |Paper01.Upper.IntervalSolver.midpoint b - gameValue A| ≤ e/2 := by
  have hn : 0 ≤ δ := by
    let i := Classical.arbitrary I
    linarith [(ha i i).1,(ha i i).2]
  let c : State I I := ⟨b.lo-δ,b.hi+δ,b.row,b.col⟩
  have hc : sound A c := by
    constructor
    · intro j
      exact (sub_le_self b.lo hn).trans ((h.1 j).trans (mean_mono b.row (fun i => (ha i j).1)))
    · intro i
      apply (mean_mono b.col (fun j => (ha i j).2)).trans
      change E b.col.val (fun j => L i j + δ) ≤ b.hi+δ
      rw [E_add,E_const b.col.property]
      exact add_le_add (h.2 i) le_rfl
  have hw' : width c ≤ e := by unfold width at *;dsimp [c];linarith
  have mid : Paper01.Upper.IntervalSolver.midpoint c = Paper01.Upper.IntervalSolver.midpoint b := by unfold Paper01.Upper.IntervalSolver.midpoint;dsimp [c];ring
  have out := output_guarantee hc hw'
  rw [mid] at out
  exact out

#print axioms restricted
#print axioms Saddle.opt
#print axioms decode_sound
#print axioms transfer
end
end Batch2

