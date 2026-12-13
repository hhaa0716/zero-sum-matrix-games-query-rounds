import Batch2Clock
import Batch2Block

namespace Batch2.Clock
open Finset Real
open scoped Classical
noncomputable section

variable {Ω H I : Type} {F : ℕ → Ω → H} {d : Ω → ℕ → ℕ} {T B K : ℕ}

structure Public (F : ℕ → Ω → H) (d : Ω → ℕ → ℕ) : Prop where
  nested : ∀ u v, u ≤ v → Known (F v) (F u)
  timed : ∀ u v x y, F u x = F v y → u = v
  flag : ∀ i, Known (F (i+1)) (fun x => d x i)

def Stop (F : ℕ → Ω → H) (s : Ω → ℕ) : Prop :=
  ∀ t x y, F t x = F t y → s x ≤ t → s x = s y

def atTime {A : Type} (v : ℕ → Ω → A) (s : Ω → ℕ) (x : Ω) := v (s x) x

variable (a : Public F d)
include a

theorem prefix_eq {t : ℕ} {x y : Ω} (h : F t x = F t y) {j : ℕ} (hj : j ≤ t) :
    totalFlag (d x) j = totalFlag (d y) j := by
  apply sum_congr rfl
  intro i hi
  exact a.flag i x y (a.nested _ _ (by have := mem_range.mp hi; omega) x y h)

theorem begin_stop (T B K : ℕ) (b : ℕ) :
    Stop F (fun x => start T B K (d x) b) := by
  induction b with
  | zero => intro t x y _ _;rfl
  | succ b ih =>
    intro t x y h le
    let u := start T B K (d x) b
    let v := start T B K (d y) b
    let m := start T B K (d x) (b+1)
    let n := start T B K (d y) (b+1)
    have c : close T B K (d x) u m := last_spec _ _
    have c' : close T B K (d y) v n := last_spec _ _
    have he : u ≤ t := c.1.trans le
    have hu : u = v := ih t x y h he
    have eq (l : ℕ) (hl : l ≤ t) :
        close T B K (d x) u l ↔ close T B K (d y) v l := by
      unfold close
      rw [prefix_eq a h he,prefix_eq a h hl,hu]
    have nm : n ≤ m := last_min ((eq m le).mp c)
    have mn : m ≤ n := last_min ((eq n (nm.trans le)).mpr c')
    exact le_antisymm mn nm

omit a in
theorem min_stop {s u : Ω → ℕ} (hs : Stop F s) (hu : Stop F u) :
    Stop F (fun x => min (s x) (u x)) := by
  intro t x y h hx
  dsimp only at hx ⊢
  by_cases p : s x ≤ t
  · have e := hs t x y h p
    by_cases q : u x ≤ t
    · rw [e,hu t x y h q]
    · have q' : ¬u y ≤ t := fun r => q ((hu t y x h.symm r).symm ▸ r)
      omega
  · have e := hu t x y h (by omega)
    have p' : ¬s y ≤ t := fun r => p ((hs t y x h.symm r).symm ▸ r)
    omega

theorem slot_stop (T B K : ℕ) (b j : ℕ) :
    Stop F (fun x => slot T B K (d x) b j) := by
  apply min_stop (s:=fun x => start T B K (d x) b+j)
    (u:=fun x => start T B K (d x) (b+1)) _ (begin_stop a T B K _)
  intro t x y h le
  exact congrArg (·+j) (begin_stop a T B K b t x y h ((Nat.le_add_right _ _).trans le))

theorem stopping_nested {s u : Ω → ℕ} (hs : Stop F s) (le : ∀ x, s x ≤ u x) :
    Known (atTime F u) (atTime F s) := by
  intro x y he
  have hu := a.timed _ _ x y he
  unfold atTime at he ⊢
  rw [← hu] at he
  rw [← hs _ _ _ he (le x)]
  exact a.nested _ _ (le x) x y he

variable [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {X : Ω → I → ℝ} {Z : ℕ → Ω → I → ℝ}

/-- Bounded optional sampling on a finite history space, using the test
function formulation of conditional expectation. -/
theorem sampled {s : Ω → ℕ} (hs : Stop F s) (le : ∀ x, s x ≤ T)
    (post : ∀ t ≤ T, Post μ X (F t) (Z t)) :
    Post μ X (atTime F s) (atTime Z s) := by
  refine ⟨fun x => (post _ (le x)).prob x,?_,?_⟩
  · intro x y h
    have eq : s x = s y := a.timed _ _ x y h
    unfold atTime at h ⊢
    rw [← eq] at h ⊢
    exact (post _ (le x)).known x y h
  intro i g hg
  let cut (t : ℕ) (x : Ω) := if s x = t then g x else 0
  have kn (t : ℕ) : Known (F t) (cut t) := by
    intro x y h
    dsimp only [cut]
    by_cases e : s x = t
    · have e' := (hs t x y h e.le).symm.trans e
      rw [if_pos e,if_pos e']
      exact hg x y (by unfold atTime;rw [e,e'];exact h)
    · have e' : s y ≠ t := fun a => e ((hs t y x h.symm a.le).symm.trans a)
      rw [if_neg e,if_neg e']
  have eq (V : ℕ → Ω → I → ℝ) :
      ∑ t ∈ range (T+1), E μ (fun x => V t x i * cut t x) =
      E μ (fun x => atTime V s x i * g x) := by
    unfold E
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [cut,mul_ite,mem_range,Nat.lt_succ_of_le (le x),atTime]
  rw [← eq Z]
  calc
    _ = ∑ t ∈ range (T+1), E μ (fun x => X x i * cut t x) := (eq (fun _ => X)).symm
    _ = _ := sum_congr rfl (fun t ht => (post t (Nat.le_of_lt_succ (mem_range.mp ht))).project
      i _ (kn t))

#print axioms begin_stop
#print axioms slot_stop
#print axioms sampled
end
end Batch2.Clock

