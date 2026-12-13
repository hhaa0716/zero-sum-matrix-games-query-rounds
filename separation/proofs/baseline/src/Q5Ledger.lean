import Q5Stage

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Paper01.Upper.IntervalSolver
variable {T : ℕ} {d L H : ℝ}
structure Book (n M : ℕ) where
  trace : ℕ → Piece n M
  live : Finset (Label n)

def Book.add (B : Book n M) (t : ℕ) (p : Piece n M) : Book n M :=
  ⟨Function.update B.trace t p,p.active⟩

def total (B : Book n M) (t : ℕ) (g : Piece n M → ℝ) :=
  ∑ j ∈ range t, g (B.trace j)
theorem total_next (B : Book n M) (t : ℕ) (p : Piece n M) (g : Piece n M → ℝ) :
    total (B.add t p) (t+1) g = total B t g + g p := by
  rw [total,sum_range_succ]
  simp only [Book.add,Function.update_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

structure Ledger (A : Board n) (D u : Finset (Label n)) (t : ℕ)
    (d L H : ℝ) (B : Book n M) [NeZero n] : Prop where
  cover : u ⊆ B.live
  size : (B.live.card:ℝ) ≤ u.card+t*(4*n*shrink L)
  center : ∀ j < t, center A (B.trace j).path = (B.trace j).z
  labels : ∀ i ∈ D, total B t (fun p => dev A p.path i) ≤ t*(3*d) + mark (i ∈ B.live)
  value : |total B t Piece.z - t*gameValue (realGame A)| ≤ t*(4*d) + weight (cmp A) B.live
  few : ∃ v : Finset (Label n), (v.card:ℝ) ≤ t*H ∧
    ∀ i ∉ v, total B t (fun p => dev A p.path i) ≤ t*d

theorem Ledger.empty [NeZero n] (A : Board n) (D u : Finset (Label n))
    (d L H : ℝ) (M : ℕ) :
    Ledger A D u 0 d L H (⟨fun _ => ⟨fun _ : Fin M => (0,0),0,u⟩,u⟩) := by
  refine ⟨subset_rfl, by simp,fun _ h => (Nat.not_lt_zero _ h).elim,?_,?_,
    ∅,by simp,fun _ _ => by simp [total]⟩
  · intro i _
    simpa only [total,sum_range_zero,Nat.cast_zero,zero_mul,zero_add] using mark_nn (i ∈ u)
  simpa only [total,sum_range_zero,Nat.cast_zero,zero_mul,zero_add,sub_zero,abs_zero] using
    weight_nn (cmp_light A) u

theorem Ledger.step [NeZero n] {A : Board n} {D u : Finset (Label n)} {B : Book n M}
    {p : Piece n M} (h : Ledger A D u t d L H B) (g : Fair A D B.live d L H p) :
    Ledger A D u (t+1) d L H (B.add t p) := by
  refine ⟨Subset.trans h.cover g.cover,?_,?_,?_,?_,?_⟩
  · dsimp only [Book.add]
    push_cast;linarith [h.size,g.add]
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
    · simp only [Book.add,Function.update_of_ne lt.ne]
      exact h.center j lt
    simp only [eq,Book.add,Function.update_self,g.exactZ]
  · intro i hi
    rw [total_next]
    dsimp only [Book.add]
    push_cast;linarith [h.labels i hi,g.labels i hi]
  · rw [total_next]
    dsimp only [Book.add]
    push_cast
    apply abs_le.mpr
    obtain ⟨l,r⟩ := abs_le.mp h.value
    obtain ⟨l',r'⟩ := abs_le.mp g.value
    constructor <;> linarith
  obtain ⟨v,size,low⟩ := h.few
  refine ⟨v ∪ exc d A p.path,?_,?_⟩
  · have cap : ((v ∪ exc d A p.path).card:ℝ) ≤ (v.card:ℝ)+(exc d A p.path).card :=
      by exact_mod_cast card_union_le v (exc d A p.path)
    push_cast;linarith [g.few]
  intro i hi
  have hv : i ∉ v := fun y => hi (mem_union_left _ y)
  have hg : dev A p.path i ≤ d := le_of_not_gt fun y =>
    hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y⟩))
  rw [total_next]
  push_cast;linarith [low i hv]

theorem ledger [NeZero n] (hroom : (k:ℝ)+T*(4*n*shrink L) ≤ m)
    (D : Finset (Label n))
    (stepper : ∀ u : Finset (Label n), u.card ≤ m →
      Can r q e (fun (x : Grid n J) (p : Piece n M) => covers M d H (board x) u →
        Fair (board x) D u d L H p))
    (hq : 0 ≤ q) (he : 0 ≤ e) (u : Finset (Label n)) (ht : t ≤ T) :
    Can (t*r) (t*q) (t*e) (fun (x : Grid n J) (B : Book n M) =>
      u.card ≤ k ∧ covers M d H (board x) u → Ledger (board x) D u t d L H B) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul,zero_mul]
    apply Can.pure _
    exact fun x _ => Ledger.empty _ _ _ _ _ _ _
  | succ t ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    apply (ih (Nat.le_of_succ_le ht)).bind
    intro B
    have enough (x : Grid n J) (y : Ledger (board x) D u t d L H B)
        (cap : u.card ≤ k) : B.live.card ≤ m := by
      apply (Nat.cast_le (α:=ℝ)).mp
      apply y.size.trans
      apply le_trans _ hroom
      exact add_le_add (Nat.cast_le.mpr cap) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_of_succ_le ht)) (by have := shrink_pos L;positivity))
    by_cases ok : B.live.card ≤ m
    · apply (stepper B.live ok).map (B.add t)
      intro x p hp old hu
      have prev := old hu
      have cov : covers M d H (board x) B.live := fun f good =>
        hu.2 f (fun i hi => good i (prev.cover hi))
      exact prev.step (hp cov)
    apply Can.trivial B hq he
    intro x old hu
    exact (ok (enough x (old hu) hu.1)).elim

#print axioms ledger
#print axioms Ledger.step
end
end Review

