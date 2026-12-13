import Q5Test
import Q5Hybrid

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Paper01.Upper.IntervalSolver

def dual [NeZero n] (A : Board n) := restricted (fun j i => realGame A i j)
def cmp [NeZero n] (A : Board n) (i : Label n) : ℝ :=
  if i.1 then (dual A).p.val i.2 else (dual A).q.val i.2
theorem cmp_light [NeZero n] (A : Board n) : light (cmp A) := by
  refine ⟨?_,?_⟩
  · rintro ⟨_|_,i⟩
    · exact (dual A).q.property.1 i
    exact (dual A).p.property.1 i
  unfold Label
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i,(dual A).p.val i) + (∑ i,(dual A).q.val i) ≤ 2
  rw [(dual A).p.property.2,(dual A).q.property.2]
  norm_num

theorem dual_value [NeZero n] (A : Board n) : (dual A).w = gameValue (realGame A) := by
  have h : lower (realGame A) (dual A).p (dual A).w := (dual A).low
  have g : upper (realGame A) (dual A).q (dual A).w := (dual A).high
  exact le_antisymm (bounds_value h g).1 (bounds_value h g).2

theorem cmp_mean [NeZero n] (hM : 0<M) (A : Board n) (f : Path n M) :
    gameValue (realGame A) - center A f ≤ E (dual A).p.val (fun i => dev A f (true,i)) ∧
    center A f - gameValue (realGame A) ≤ E (dual A).q.val (fun i => dev A f (false,i)) := by
  rw [←dual_value]
  simp only [row_dev,col_dev hM]
  rw [E_sub,E_sub,E_const (dual A).p.property,E_const (dual A).q.property]
  constructor
  · apply sub_le_sub_right
    rw [exchange,←E_const (uniform_prob hM) (dual A).w]
    exact E_mono (uniform_prob hM) (fun t => (dual A).low (f t).2)
  apply sub_le_sub_left
  rw [exchange,←E_const (uniform_prob hM) (dual A).w]
  exact E_mono (uniform_prob hM) (fun t => (dual A).high (f t).1)

theorem side_le {μ : Label n → ℝ} (h : light μ) (s : Bool) (u : Finset (Label n)) :
    E (fun i => μ (s,i)) (fun i => mark ((s,i) ∈ u)) ≤ weight μ u := by
  rw [weight_mark,Fintype.sum_prod_type]
  have nn (b : Bool) : 0 ≤ ∑ i, μ (b,i)*mark ((b,i) ∈ u) :=
    sum_nonneg fun _ _ => mul_nonneg (h.1 _) (mark_nn _)
  exact single_le_sum (f:=fun b => ∑ i, μ (b,i)*mark ((b,i) ∈ u))
    (fun b _ => nn b) (mem_univ s)

theorem cmp_error [NeZero n] (hM : 0<M) (A : Board n) (f : Path n M)
    (B : Finset (Label n)) (d : ℝ)
    (h : ∀ i, dev A f i ≤ d+mark (i ∈ B)) :
    |center A f-gameValue (realGame A)| ≤ d + weight (cmp A) B := by
  obtain ⟨lo,hi⟩ := cmp_mean hM A f
  have bound (s : Bool) (hp : Prob (fun i => cmp A (s,i))) :
      E (fun i => cmp A (s,i)) (fun i => dev A f (s,i)) ≤ d + weight (cmp A) B := by
    apply (E_mono hp (fun i => h (s,i))).trans
    rw [E_add,E_const hp]
    exact add_le_add le_rfl (side_le (cmp_light A) s B)
  have g := lo.trans (bound true (dual A).p.property)
  exact abs_le.mpr ⟨by linarith, hi.trans (bound false (dual A).q.property)⟩

#print axioms cmp_error
end
end Review

