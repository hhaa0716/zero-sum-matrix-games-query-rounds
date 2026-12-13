import Batch2Series
import Batch2Scale

/-! The 962 kernel estimate of the minimum-payoff comparison.
The witness and threshold may depend on the entire terminal outcome. -/
namespace Batch2
open Finset Real
open scoped Classical
noncomputable section

variable {Ω I Ht : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → Ht}
variable {T : ℕ} {v : ℕ → Ω → I → ℝ} {X : Ω → I → ℝ} {w : Ω → ℝ}

def deficit (P : ℕ → Ω → Ω → ℝ) (v : ℕ → Ω → I → ℝ) (T : ℕ)
    (X : Ω → I → ℝ) (w : Ω → ℝ) (x : Ω) :=
  ∑ t ∈ range T, E (P t x) (fun y => max (w x - E (X x) (v t y)) 0)

theorem deficit_path (k : Kernel μ F P T)
    (bounded : ∀ t < T, ∀ y i, v t y i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    {H : ℝ} (hH : 0 < H) (J : ℕ) (hj : 1 ≤ 2^J*H) (x : Ω) :
    deficit P v T X w x ≤ T*H +
      ∑ j ∈ range J, (2^j*H) * tail P v T (2^j*H) X w x := by
  have single (t : ℕ) (ht : t < T) :
      E (P t x) (fun y => max (w x - E (X x) (v t y)) 0) ≤
      H + ∑ j ∈ range J, (2^j*H)* E (P t x) (fun y => short (2^j*H) (w x) (X x) (v t y)) := by
    have one (y : Ω) :
        max (w x - E (X x) (v t y)) 0 ≤
        H + ∑ j ∈ range J, (2^j*H)*short (2^j*H) (w x) (X x) (v t y) := by
      have non := E_nn (hp x) (f:=v t y) (fun i => (bounded t ht y i).1)
      have le : w x - E (X x) (v t y) ≤ 2^J*H := by linarith [(hw x).2]
      apply (dyadic J hH le).trans_eq
      apply congrArg (H + ·)
      apply sum_congr rfl
      intro j _
      unfold short
      split_ifs <;> first | rfl | linarith
    have a := E_mono (k.valid t ht x) one
    rw [E_add,E_const (k.valid t ht x), E_range] at a
    simpa only [E_mul] using a
  apply (sum_le_sum (s:=range T) (fun t ht => single t (mem_range.mp ht))).trans_eq
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  simp only [tail,mul_sum]

/-- Uniform over all finite public filtrations and conditional kernels. -/
theorem kernel_bound [Nonempty I] (k : Kernel μ F P T)
    (bounded : ∀ t < T, ∀ y i, v t y i ∈ Set.Icc (0:ℝ) 1)
    (adapt : ∀ t < T, Known (F (t+1)) (v t))
    (hp : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (fit : ∀ t < T, ∀ x, w x ≤ E (X x) (v t x))
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) :
    E μ (deficit P v T X w) ≤ 962 * √((T:ℝ)*(1 + log (Fintype.card I/(T:ℝ)))) := by
  classical
  let L := 1 + log (Fintype.card I/(T:ℝ))
  let H := √((T:ℝ)*L)/(T:ℝ)
  have ht0 : 0 < (T:ℝ) := by positivity
  have hnt' : (T:ℝ) ≤ Fintype.card I := by exact_mod_cast hnt
  have l : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg ((one_le_div ht0).mpr hnt'))
  have l0 : 0 < L := by linarith
  have h : 0 < H := by unfold H;positivity
  have hs : (T:ℝ)*H = √((T:ℝ)*L) := mul_div_cancel₀ _ ht0.ne'
  have he : (T:ℝ)*H^2 = L := by
    unfold H
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have ex : ∃ j : ℕ, 1 < 2^j*H := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/H) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,(div_lt_iff₀ h).mp hj⟩
  let J := Nat.find ex
  have hi : 1 ≤ 2^J*H := (Nat.find_spec ex).le
  have a := E_mono k.prob (deficit_path k bounded hp hw h J hi)
  rw [E_add,E_const k.prob,E_range] at a
  apply a.trans
  change _ ≤ 962*√((T:ℝ)*L)
  rw [← hs]
  apply le_trans _ (scale_sum J ht0 h he)
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  rw [E_mul]
  have lo : 2^j*H ≤ (1:ℝ) := le_of_not_gt (Nat.find_min ex (mem_range.mp hj))
  exact mul_le_mul_of_nonneg_left
    (tail_mean k bounded adapt hp hw fit j _ (by positivity) lo H L ht0 hnt' rfl l he rfl)
    (by positivity)

#print axioms deficit_path
#print axioms kernel_bound
end
end Batch2

