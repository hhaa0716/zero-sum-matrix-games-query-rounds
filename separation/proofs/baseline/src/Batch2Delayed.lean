import Batch2Block

/-! Expected delay regret across padded blocks. The delay count uses the
opponent's posterior. The drift and endpoint substitution use the player's
own posterior. In particular no instantaneous revelation is assumed. -/
namespace Batch2
open Finset Real
noncomputable section
variable {Ω I H : Type} [Fintype Ω] [Fintype I] [Nonempty I]
variable {μ : Ω → ℝ} {X : Ω → I → ℝ} {B K M : ℕ}
variable {F : ℕ → ℕ → Ω → H} {Z : ℕ → ℕ → Ω → I → ℝ}

structure Blocks (μ : Ω → ℝ) (X : Ω → I → ℝ)
    (F : ℕ → ℕ → Ω → H) (Z : ℕ → ℕ → Ω → I → ℝ) (B : ℕ) : Prop where
  within : ∀ b, Stream μ X (F b) (Z b)
  refine : ∀ i j, i ≤ j → Known (F j 0) (F i 0)
  shift : ∀ i, Z (i+1) 0 = Z i B

variable (hμ : Prob μ) (full : ∀ x, 0 < μ x) (s : Blocks μ X F Z B)
variable {d : ℕ → ℕ → Ω → ℝ}
include hμ s

theorem blocks_info (M : ℕ) :
    ∑ b ∈ range M, cost μ (Z b B) (Z b 0) ≤ log (Fintype.card I) := by
  have a : Stream μ X (fun b => F b 0) (fun b => Z b 0) :=
    ⟨fun b => (s.within b).post 0,s.refine⟩
  simpa only [s.shift] using entropy_total hμ a M

include full

theorem all_counts
    (e : ∀ b < M, ∀ j < B, E μ (d b j) ≤ E μ (fun x => rate (Z b 0 x) (Z b j x))) :
    (∑ b ∈ range M, ∑ j ∈ range B, E μ (d b j)) ≤ 5 * B * log (Fintype.card I) := by
  have h := sum_le_sum (s:=range M)
    (fun b hb => count_block hμ full (s.within b) (e b (mem_range.mp hb)))
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (blocks_info hμ s M) (by positivity))

theorem all_motion
    (hd : ∀ b < M, ∀ j < B, Known (F b (j+1)) (d b j))
    (lo : ∀ b < M, ∀ j < B, ∀ x, 0 ≤ d b j x)
    (hi : ∀ b < M, ∀ j < B, ∀ x, d b j x ≤ 1)
    (cap : ∀ b < M, ∀ x, ∑ j ∈ range B, d b j x ≤ (K:ℝ)) :
    (∑ b ∈ range M, ∑ j ∈ range B, motion μ (d b j) (Z b B) (Z b j)) ≤
      4 * (K+1:ℝ) * log (Fintype.card I) := by
  have h := sum_le_sum (s:=range M)
    (fun b hb => drift_block hμ full (s.within b) (hd b (mem_range.mp hb))
      (lo b (mem_range.mp hb)) (hi b (mem_range.mp hb)) (cap b (mem_range.mp hb)))
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (blocks_info hμ s M) (by positivity))

def reward (z v : I → ℝ) := ∑ i, z i * v i

omit s full [Nonempty I] in
theorem end_pay {G : Ω → H} {Q z : Ω → I → ℝ}
    {d w : Ω → ℝ} {v : Ω → I → ℝ} (a : Post μ X G Q)
    (hd : ∀ x, 0 ≤ d x) (hv : ∀ x i, |v x i| ≤ 1)
    (visible : ∀ i, Known G (fun x => d x * v x i))
    (hw : ∀ x, d x * w x ≤ d x * reward (X x) (v x)) :
    E μ (fun x => d x * (w x - reward (z x) (v x))) ≤
      E μ (fun x => d x * dist (Q x) (z x)) := by
  have project : E μ (fun x => d x * reward (X x) (v x)) =
      E μ (fun x => d x * reward (Q x) (v x)) := by
    have eq (P : Ω → I → ℝ) : E μ (fun x => d x * reward (P x) (v x)) =
        ∑ i, E μ (fun x => P x i * (d x * v x i)) := by
      rw [← E_sum]
      apply congrArg (E μ)
      funext x
      unfold reward
      rw [mul_sum]
      apply sum_congr rfl
      intros;ring
    rw [eq,eq]
    exact sum_congr rfl (fun i _ => a.project i _ (visible i))
  simp only [mul_sub,E_sub]
  apply (sub_le_sub (E_mono hμ hw) le_rfl).trans
  rw [project,← E_sub]
  apply E_mono hμ
  intro x
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hd x)
  rw [reward,reward,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv x i)

omit s full [Nonempty I] in
theorem young_step {Q z : Ω → I → ℝ} {d : Ω → ℝ} (hd : ∀ x, 0 ≤ d x) (a : ℝ) :
    2*a*E μ (fun x => d x * dist (Q x) (z x)) ≤
      a^2*E μ d + motion μ d Q z := by
  unfold motion
  rw [← E_mul,← E_mul,← E_add]
  apply E_mono hμ
  intro x
  nlinarith only [mul_nonneg (hd x) (sq_nonneg (a-dist (Q x) (z x)))]

/-- Total delayed regret. Given a matching opponent posterior stream, the
only numerical premise is the chosen block-size inequality. -/
theorem delayed_total {G : ℕ → ℕ → Ω → H} {Y : Ω → I → ℝ}
    {W : ℕ → ℕ → Ω → I → ℝ} (opp : Blocks μ Y G W B)
    {v : ℕ → ℕ → Ω → I → ℝ} {w : Ω → ℝ}
    (hd : ∀ b < M, ∀ j < B, Known (F b (j+1)) (d b j))
    (lo : ∀ b < M, ∀ j < B, ∀ x, 0 ≤ d b j x)
    (hi : ∀ b < M, ∀ j < B, ∀ x, d b j x ≤ 1)
    (cap : ∀ b < M, ∀ x, ∑ j ∈ range B, d b j x ≤ (K:ℝ))
    (e : ∀ b < M, ∀ j < B, E μ (d b j) ≤ E μ (fun x => rate (W b 0 x) (W b j x)))
    (hv : ∀ b < M, ∀ j < B, ∀ x i, |v b j x i| ≤ 1)
    (visible : ∀ b < M, ∀ j < B, ∀ i, Known (F b B) (fun x => d b j x * v b j x i))
    (hw : ∀ b < M, ∀ j < B, ∀ x, d b j x * w x ≤ d b j x * reward (X x) (v b j x))
    (hK : 1 ≤ K) {U : ℝ} (hU : 0 < U)
    (params : (B:ℝ) * K * (log (Fintype.card I))^2 ≤ U^2) :
    (∑ b ∈ range M, ∑ j ∈ range B, E μ (fun x => d b j x *
      (w x - reward (Z b j x) (v b j x)))) ≤ 7*U := by
  let Wt := ∑ b ∈ range M, ∑ j ∈ range B, E μ
    (fun x => d b j x * dist (Z b B x) (Z b j x))
  refine le_trans (b:=Wt) ?_ ?_
  · apply sum_le_sum
    intro b hb
    have hb' := mem_range.mp hb
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact end_pay hμ ((s.within b).post B) (lo b hb' j hj') (hv b hb' j hj')
      (visible b hb' j hj') (hw b hb' j hj')
  let C := 5 * B * log (Fintype.card I)
  let D := 4 * (K+1:ℝ) * log (Fintype.card I)
  have total (a : ℝ) : 2*a*Wt ≤ a^2*C+D := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (all_counts hμ full opp e) (sq_nonneg a)) (all_motion hμ full s hd lo hi cap))
    unfold Wt
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro j hj
    exact young_step hμ (lo b (mem_range.mp hb) j (mem_range.mp hj)) a
  have lg : 0 ≤ log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α:=I)))
  have c0 : 0 ≤ C := by unfold C;positivity
  have d0 : 0 ≤ D := by unfold D;positivity
  have cd : C*D ≤ 40*U^2 := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    unfold C D
    nlinarith only [params,mul_nonneg (show 0 ≤ (B:ℝ)*(log (Fintype.card I))^2 by positivity)
      (sub_nonneg.mpr hk)]
  by_cases h : C = 0
  · have hh := total ((D+1)/(7*U))
    rw [h,mul_zero,zero_add] at hh
    by_contra! bad
    have hp : 0 < (D+1)/(7*U) := by positivity
    have ht := mul_lt_mul_of_pos_left bad hp
    rw [div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  · have hh := mul_le_mul_of_nonneg_left (total (Wt/C)) c0
    field_simp at hh
    nlinarith

#print axioms all_counts
#print axioms all_motion
#print axioms end_pay
#print axioms delayed_total
end
end Batch2

