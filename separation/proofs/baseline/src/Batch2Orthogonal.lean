import Batch2Tests
namespace Batch2
open Finset Real
noncomputable section
variable {Ω H : Type} [Fintype Ω]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → H} {T : ℕ}

def centered (P : ℕ → Ω → Ω → ℝ) (d : ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :=
  d t x - E (P t x) (d t)
def acc (P : ℕ → Ω → Ω → ℝ) (d : ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :=
  ∑ j ∈ range t, centered P d j x

theorem variance (k : Kernel μ F P T) (d : ℕ → Ω → ℝ)
    (hd : ∀ t < T, Known (F (t+1)) (d t)) (bd : ∀ t < T, ∀ x, d t x ∈ Set.Icc (0:ℝ) 1) :
    E μ (fun x => (acc P d T x)^2) ≤ T := by
  have kn (t : ℕ) (ht : t ≤ T) : Known (F t) (acc P d t) := by
    intro x y h
    apply sum_congr rfl
    intro j hj
    have e := mem_range.mp hj
    rw [centered,centered,hd j (by omega) x y (k.nested _ _ (by omega) x y h),
      k.known j (by omega) x y (k.nested _ _ e.le x y h)]
  have bound (t : ℕ) (ht : t < T) (x : Ω) : (centered P d t x)^2 ≤ 1 := by
    have lo := E_nn (k.valid t ht x) (f:=d t) (fun y => (bd t ht y).1)
    have hi := E_mono (k.valid t ht x) (f:=d t) (g:=fun _ => 1)
      (fun y => (bd t ht y).2)
    rw [E_const (k.valid t ht x)] at hi
    unfold centered
    nlinarith [(bd t ht x).1,(bd t ht x).2]
  have step (t : ℕ) (ht : t < T) :
      E μ (fun x => (acc P d (t+1) x)^2) ≤ E μ (fun x => (acc P d t x)^2) + 1 := by
    have cross : E μ (fun x => acc P d t x * centered P d t x) = 0 := by
      simp only [centered,mul_sub,E_sub,k.apply t ht (d t) _ (kn t ht.le),sub_self]
    have eq (x : Ω) : (acc P d (t+1) x)^2 =
        (acc P d t x)^2 + 2*(acc P d t x * centered P d t x) + (centered P d t x)^2 := by
      unfold acc
      rw [sum_range_succ];ring
    simp only [eq,E_add,E_mul,cross,mul_zero,add_zero]
    apply add_le_add le_rfl
    exact (E_mono k.prob (g:=fun _ => 1) (bound t ht)).trans_eq (E_const k.prob _)
  have all (t : ℕ) (ht : t ≤ T) : E μ (fun x => (acc P d t x)^2) ≤ t := by
    induction t with
    | zero => simp [acc,E_const k.prob]
    | succ t ih =>
      rw [Nat.cast_succ]
      exact (step t (by omega)).trans (add_le_add (ih (by omega)) le_rfl)
  exact all T le_rfl

theorem orthogonal (k : Kernel μ F P T) (d : ℕ → Ω → ℝ)
    (hd : ∀ t < T, Known (F (t+1)) (d t)) (bd : ∀ t < T, ∀ x, d t x ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < T) {w : Ω → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    E μ (fun x => w x * acc P d T x) ≤ √(T:ℝ) := by
  have hpos : 0 < √(T:ℝ) := by positivity
  have h (x : Ω) : 2*√(T:ℝ)*(w x * acc P d T x) ≤ (T:ℝ) + (acc P d T x)^2 := by
    have we : (w x * acc P d T x)^2 ≤ (acc P d T x)^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hw x).1,(hw x).2])
    nlinarith only [sq_nonneg (√(T:ℝ)-w x*acc P d T x),Real.sq_sqrt (Nat.cast_nonneg T),we]
  have e := E_mono k.prob h
  rw [E_mul,E_add,E_const k.prob] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*√(T:ℝ) by positivity)
  nlinarith only [variance k d hd bd,e,Real.sq_sqrt (Nat.cast_nonneg T)]

#print axioms variance
#print axioms orthogonal
end
end Batch2

