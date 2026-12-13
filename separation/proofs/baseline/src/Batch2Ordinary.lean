import Batch2Orthogonal
import Batch2Kernel

/-! The ordinary shortfall of a posterior policy. The mask is predictable
only after the step, and all hidden vectors may depend on the full path. -/
namespace Batch2
open Finset Real
noncomputable section
variable {Ω H I : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → H} {T : ℕ}
variable {X : Ω → I → ℝ} {Z v : ℕ → Ω → I → ℝ} {O : ℕ → Ω → ℝ} {w : Ω → ℝ}

def mask (O : ℕ → Ω → ℝ) (v : ℕ → Ω → I → ℝ) (t : ℕ) (x : Ω) :=
  if O t x = 1 then v t x else fun _ => 1

theorem project_ordinary (k : Kernel μ F P T)
    {t : ℕ} (ht : t < T) (p : Post μ X (F t) (Z t)) (O : ℕ → Ω → ℝ) (v : ℕ → Ω → I → ℝ) :
    E μ (fun x => O t x * E (Z t x) (v t x)) =
      E μ (fun x => E (P t x) (fun y => O t y * E (X x) (v t y))) := by
  let f (i : I) (y : Ω) := O t y * v t y i
  let g (i : I) (x : Ω) := E (P t x) (f i)
  have known (i : I) : Known (F t) (g i) := by
    intro x y h
    unfold g
    rw [k.known t ht x y h]
  have eq (i : I) : E μ (fun x => Z t x i * f i x) = E μ (fun x => X x i * g i x) := by
    have h : Known (F t) (fun x => Z t x i) :=
      fun x y he => congrFun (p.known x y he) i
    exact (k.apply t ht (f i) _ h).trans (p.project i (g i) (known i)).symm
  calc
    _ = E μ (fun x => ∑ i, Z t x i * f i x) := by
      apply congrArg (E μ)
      funext x
      rw [E,mul_sum]
      exact sum_congr rfl fun i _ => by unfold f;ring
    _ = E μ (fun x => ∑ i, X x i * g i x) := by
      rw [E_sum,E_sum]
      exact sum_congr rfl (fun i _ => eq i)
    _ = _ := by
      apply congrArg (E μ)
      funext x
      simp only [g,f,E,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

theorem ordinary_step (k : Kernel μ F P T)
    {t : ℕ} (ht : t < T) (p : Post μ X (F t) (Z t))
    (ho : ∀ x, O t x = 0 ∨ O t x = 1) (v : ℕ → Ω → I → ℝ) (w : Ω → ℝ) :
    E μ (fun x => O t x * (w x - E (Z t x) (v t x))) ≤
    E μ (fun x => w x * centered P O t x) +
    E μ (fun x => E (P t x) (fun y => max (w x - E (X x) (mask O v t y)) 0)) := by
  have eq (x : Ω) :
      O t x * w x = w x*centered P O t x + E (P t x) (fun y => w x*O t y) := by
    rw [centered,E_mul];ring
  simp only [mul_sub,E_sub,eq,E_add,project_ordinary k ht p O v]
  rw [add_sub_assoc]
  apply add_le_add le_rfl
  rw [← E_sub]
  apply E_mono k.prob
  intro x
  rw [← E_sub]
  apply E_mono (k.valid t ht x)
  intro y
  rcases ho y with e|e
  · rw [e,mul_zero,zero_mul,sub_zero]
    exact le_max_right _ _
  · rw [e,mul_one,one_mul,mask,if_pos e]
    exact le_max_left _ _

def ordinaryLoss (μ : Ω → ℝ) (O : ℕ → Ω → ℝ) (w : Ω → ℝ) (Z v : ℕ → Ω → I → ℝ)
    (T : ℕ) := ∑ t ∈ range T, E μ (fun x => O t x * (w x - E (Z t x) (v t x)))

def resolution (n T : ℕ) := √((T:ℝ)*(1 + log ((n:ℝ)/T)))

theorem ordinary_total [Nonempty I] (k : Kernel μ F P T)
    (hp : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (bounded : ∀ t < T, ∀ x i, v t x i ∈ Set.Icc (0:ℝ) 1)
    (fit : ∀ t < T, ∀ x, w x ≤ E (X x) (v t x))
    (post : ∀ t < T, Post μ X (F t) (Z t))
    (flag : ∀ t < T, ∀ x, O t x = 0 ∨ O t x = 1)
    (observe : ∀ t < T, Known (F (t+1)) (O t))
    (revealed : ∀ t < T, Known (F (t+1)) (mask O v t))
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) :
    ordinaryLoss μ O w Z v T ≤ 963 * resolution (Fintype.card I) T := by
  have rangeO (t : ℕ) (e : t < T) (x : Ω) : O t x ∈ Set.Icc (0:ℝ) 1 := by
    rcases flag t e x with a|a <;> simp [a]
  have bv (t : ℕ) (e : t < T) (x : Ω) (i : I) : mask O v t x i ∈ Set.Icc (0:ℝ) 1 := by
    unfold mask;split
    · exact bounded t e x i
    · simp
  have fv (t : ℕ) (e : t < T) (x : Ω) : w x ≤ E (X x) (mask O v t x) := by
    unfold mask;split
    · exact fit t e x
    · rw [E_const (hp x)]
      exact (hw x).2
  have ker := kernel_bound k bv revealed hp hw fv ht hnt
  have orth := orthogonal k O observe rangeO ht hw
  have tot := sum_le_sum (s:=range T) (fun t he =>
    ordinary_step k (mem_range.mp he) (post t (mem_range.mp he)) (flag t (mem_range.mp he)) v w)
  rw [sum_add_distrib,← E_range,← E_range,← E_range] at tot
  unfold ordinaryLoss
  rw [← E_range]
  apply tot.trans
  unfold acc at orth
  simp only [mul_sum] at orth
  apply (add_le_add orth ker).trans
  unfold resolution
  have hi : 1 ≤ (Fintype.card I:ℝ)/T :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hnt)
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ 1+log ((Fintype.card I:ℝ)/T) by linarith [Real.log_nonneg hi])
    (Nat.cast_nonneg T))
  rw [mul_one] at h
  linarith

#print axioms project_ordinary
#print axioms ordinary_total
end
end Batch2

