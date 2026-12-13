import Batch2Stop
import Batch2Packet

namespace Batch2.Run
open Finset Clock Lot
open scoped Classical
noncomputable section

abbrev Action (n : ℕ) := Mark (Fin n)
abbrev Move (n : ℕ) := Action n × Action n
abbrev Raw (n T : ℕ) := Fin T → Move n

variable {n T B K : ℕ} [NeZero n] {x y : Raw n T} {u t : ℕ}

def pick {A : Type} (b : Bool) (m : A × A) := if b then m.2 else m.1

def step (x : Raw n T) (t : ℕ) : Move n := if h : t < T then x ⟨t,h⟩ else default
def trim (t : ℕ) (x : Raw n T) : Raw n T := fun i => if i.val < t then x i else default
def charge (x : Raw n T) (t : ℕ) : ℕ :=
  if (step x t).1.2 || (step x t).2.2 then 1 else 0
def begin (B K : ℕ) (x : Raw n T) (b : ℕ) := start T B K (charge x) b
def cut (B K t : ℕ) (x : Raw n T) :=
  ((range (t+1)).filter (fun a => ∃ b, begin B K x b = a)).sup id

theorem step_lt (x : Raw n T) (ht : t < T) : step x t = x ⟨t,ht⟩ := dif_pos ht
theorem trim_full (x : Raw n T) : trim T x = x := funext fun i => if_pos i.isLt
theorem trim_zero (x : Raw n T) : trim 0 x = default := by funext i;simp [trim]
theorem trim_known (e : trim t x = trim t y) (h : u ≤ t) : trim u x = trim u y := by
  funext i
  by_cases hi : i.val < u
  · simpa only [trim,if_pos hi,if_pos (hi.trans_le h)] using congrFun e i
  · simp [trim,hi]
theorem step_known (e : trim t x = trim t y) (h : u < t) : step x u = step y u := by
  by_cases hu : u < T
  · simpa only [trim,step,dif_pos hu,if_pos h] using congrFun e ⟨u,hu⟩
  · simp [step,hu]

theorem trim_self (h : u ≤ t) (x : Raw n T) : trim u (trim t x) = trim u x := by
  funext i
  by_cases hi : i.val < u
  · simp [trim,hi,hi.trans_le h]
  · simp [trim,hi]

theorem raw_public : Public (fun t (x : Raw n T) => (t,trim t x)) charge := by
  constructor
  · intro u t h x y e
    exact Prod.ext rfl (trim_known (congrArg Prod.snd e) h)
  · intro u t x y e
    exact congrArg Prod.fst e
  · intro i x y e
    dsimp only [charge]
    rw [step_known (congrArg Prod.snd e) (Nat.lt_succ_self i)]

theorem begin_known (e : trim t x = trim t y) {b : ℕ} (h : begin B K x b ≤ t) :
    begin B K x b = begin B K y b :=
  begin_stop raw_public T B K b t x y (Prod.ext rfl e) h

theorem cut_known (B K : ℕ) (e : trim t x = trim t y) : cut B K t x = cut B K t y := by
  unfold cut
  congr 1
  apply filter_congr
  intro i hi
  have le : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
  constructor
  · rintro ⟨b,rfl⟩; exact ⟨b,(begin_known e le).symm⟩
  · rintro ⟨b,rfl⟩; exact ⟨b,(begin_known e.symm le).symm⟩

theorem cut_le (B K t : ℕ) (x : Raw n T) : cut B K t x ≤ t :=
  Finset.sup_le_iff.mpr fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

theorem le_cut {b : ℕ} (h : begin B K x b ≤ t) : begin B K x b ≤ cut B K t x :=
  le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),⟨b,rfl⟩⟩)

theorem cut_mono (B K : ℕ) (x : Raw n T) (h : u ≤ t) : cut B K u x ≤ cut B K t x := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  obtain ⟨hi,⟨b,rfl⟩⟩ := mem_filter.mp hi
  exact le_cut ((Nat.le_of_lt_succ (mem_range.mp hi)).trans h)

theorem cut_interval {b : ℕ} (lo : begin B K x b ≤ t) (hi : t < begin B K x (b+1)) :
    cut B K t x = begin B K x b := by
  apply le_antisymm _ (le_cut lo)
  apply Finset.sup_le_iff.mpr
  intro i hi'
  obtain ⟨hi',⟨c,rfl⟩⟩ := mem_filter.mp hi'
  have cb : c ≤ b := by
    by_contra! e
    have l : begin B K x (b+1) ≤ begin B K x c := Clock.mono _ _ _ _ e
    exact (not_le_of_gt hi) (l.trans (Nat.le_of_lt_succ (mem_range.mp hi')))
  exact Clock.mono _ _ _ _ cb

theorem cut_begin (B K : ℕ) (x : Raw n T) (b : ℕ) :
    cut B K (begin B K x b) x = begin B K x b := le_antisymm (cut_le _ _ _ _) (le_cut le_rfl)

theorem complete (hB : 0 < B) (hK : 0 < K) {m : ℕ}
    (h : used T B K (charge x) ≤ m) : begin B K x m = T := by
  apply le_antisymm (horizon _ _ _ _ _)
  by_contra! small
  have mt : m < T := by
    by_contra! bad
    have e : begin B K x T ≤ begin B K x m := Clock.mono _ _ _ _ bad
    exact (not_le_of_gt small) ((finish _ hB hK _).symm.le.trans e)
  let f := fun b => if begin B K x b < T then (1:ℝ) else 0
  have lower : (m:ℝ)+1 = ∑ i ∈ range (m+1), f i := by
    have eq (i : ℕ) (hi : i ∈ range (m+1)) : f i = 1 :=
      if_pos (lt_of_le_of_lt (Clock.mono _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))) small)
    rw [sum_congr rfl eq]
    simp
  have e : ∑ i ∈ range (m+1), f i ≤ used T B K (charge x) :=
    sum_le_sum_of_subset_of_nonneg (range_mono mt) (fun _ _ _ => ite_nonneg zero_le_one le_rfl)
  linarith

#print axioms cut_interval
#print axioms complete
end
end Batch2.Run

