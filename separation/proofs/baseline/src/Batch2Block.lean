import Batch2Posterior

/-! Delays in a block. A two-stage projection controls flags which are
unknown before the step. It replaces the maximal-inequality argument and
uses only conditional expectations on finite public histories. -/
namespace Batch2
open Finset Real
noncomputable section
variable {Ω I H : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {X : Ω → I → ℝ}

def cost (μ : Ω → ℝ) (Q P : Ω → I → ℝ) :=
  E μ (fun x => kl (Q x) (P x))
def wt (μ d : Ω → ℝ) (Q P : Ω → I → ℝ) :=
  E μ (fun x => d x * kl (Q x) (P x))
def motion (μ d : Ω → ℝ) (Q P : Ω → I → ℝ) :=
  E μ (fun x => d x * (dist (Q x) (P x))^2)

structure Stream (μ : Ω → ℝ) (X : Ω → I → ℝ) (F : ℕ → Ω → H)
    (Z : ℕ → Ω → I → ℝ) : Prop where
  post : ∀ j, Post μ X (F j) (Z j)
  refines : ∀ j k, j ≤ k → Known (F k) (F j)

variable {F : ℕ → Ω → H} {Z : ℕ → Ω → I → ℝ}
variable (hμ : Prob μ) (full : ∀ x, 0 < μ x) (s : Stream μ X F Z)
variable {B K : ℕ}
include s

theorem telescope (m : ℕ) :
    (∑ j ∈ range m, cost μ (Z (j+1)) (Z j)) = cost μ (Z m) (Z 0) := by
  have eq (j : ℕ) : cost μ (Z (j+1)) (Z j) =
      E μ (fun x => ent (Z (j+1) x)) - E μ (fun x => ent (Z j x)) :=
    entropy_step (s.post j) (s.post (j+1)) (s.refines j (j+1) (by omega))
  rw [show cost μ (Z m) (Z 0) =
    E μ (fun x => ent (Z m x)) - E μ (fun x => ent (Z 0 x)) from
      entropy_step (s.post 0) (s.post m) (s.refines 0 m (by omega))]
  simp only [eq]
  exact sum_range_sub (fun j => E μ (fun x => ent (Z j x))) m

include hμ in
theorem entropy_total [Nonempty I] (m : ℕ) :
    (∑ j ∈ range m, cost μ (Z (j+1)) (Z j)) ≤ log (Fintype.card I) := by
  rw [telescope s m,cost,entropy_step (s.post 0) (s.post m) (s.refines 0 m (by omega))]
  have lo := E_mono hμ (f:=fun _ => -log (Fintype.card I)) (g:=fun x => ent (Z 0 x))
    (fun x => ent_ge ((s.post 0).prob x))
  have hi := E_mono hμ (g:=fun _ => 0) (f:=fun x => ent (Z m x))
    (fun x => ent_le ((s.post m).prob x))
  rw [E_const hμ] at lo hi
  linarith

include hμ full

theorem mono_cost {j : ℕ} (hj : j ≤ B) :
    cost μ (Z j) (Z 0) ≤ cost μ (Z B) (Z 0) := by
  have nn : 0 ≤ cost μ (Z B) (Z j) := E_nn hμ fun x =>
    kl_nn ((s.post B).prob x) ((s.post j).prob x) (support full (s.post j) (s.post B)
      (s.refines j B hj) x)
  unfold cost at *
  rw [entropy_step (s.post j) (s.post B) (s.refines j B hj)] at nn
  rw [entropy_step (s.post 0) (s.post j) (s.refines 0 j (by omega)),
    entropy_step (s.post 0) (s.post B) (s.refines 0 B (by omega))]
  linarith

/-- Own delay flags. Padding an ended block with dummy zero flags is valid. -/
theorem count_block {d : ℕ → Ω → ℝ}
    (h : ∀ j < B, E μ (d j) ≤ E μ (fun x => rate (Z 0 x) (Z j x))) :
    (∑ j ∈ range B, E μ (d j)) ≤ 5 * B * cost μ (Z B) (Z 0) := by
  calc
    _ ≤ ∑ _ ∈ range B, 5 * cost μ (Z B) (Z 0) := by
      apply sum_le_sum
      intro j hj
      have h0 := mem_range.mp hj
      apply (h j h0).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (mono_cost hμ full s h0.le)
        (by norm_num : (0:ℝ) ≤ 5))
      rw [cost,← E_mul]
      exact E_mono hμ fun x => delay_kl ((s.post 0).prob x) ((s.post j).prob x)
        (support full (s.post 0) (s.post j) (s.refines 0 j (by omega)) x)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul];ring

/-- The flag belongs to F(j+1) and need not belong to F(j). -/
theorem step_flag {d : Ω → ℝ} {j : ℕ} (hj : j < B) (hd : Known (F (j+1)) d)
    (lo : ∀ x, 0 ≤ d x) (hi : ∀ x, d x ≤ 1) :
    motion μ d (Z B) (Z j) ≤
      4 * (wt μ d (Z B) (Z 0) + cost μ (Z (j+1)) (Z j)) := by
  have aux (k : ℕ) (hk : k ≤ j+1) :
      wt μ d (Z B) (Z k) = wt μ d (Z B) (Z (j+1)) + wt μ d (Z (j+1)) (Z k) :=
    weighted (s.post k) (s.post (j+1)) (s.post B)
      (s.refines _ _ hk) (s.refines _ _ (by omega)) d hd
  have nn (k : ℕ) (hk : k ≤ j+1) (x : Ω) : 0 ≤ kl (Z (j+1) x) (Z k x) :=
    kl_nn ((s.post (j+1)).prob x) ((s.post k).prob x)
      (support full (s.post k) (s.post (j+1)) (s.refines _ _ hk) x)
  have pos : 0 ≤ wt μ d (Z (j+1)) (Z 0) :=
    E_nn hμ (fun x => mul_nonneg (lo x) (nn 0 (by omega) x))
  have sub : wt μ d (Z (j+1)) (Z j) ≤ cost μ (Z (j+1)) (Z j) :=
    E_mono hμ fun x => mul_le_of_le_one_left (nn j (by omega) x) (hi x)
  calc
    _ ≤ 4 * wt μ d (Z B) (Z j) := by
      rw [wt,← E_mul]
      apply E_mono hμ
      intro x
      rw [mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (dist_sq ((s.post B).prob x) ((s.post j).prob x)
          (support full (s.post j) (s.post B) (s.refines _ _ hj.le) x)) (lo x)
    _ ≤ _ := by rw [aux j (by omega),aux 0 (by omega)];linarith

/-- On this side d now denotes the opponent's delayed flags. -/
theorem drift_block {d : ℕ → Ω → ℝ}
    (hd : ∀ j < B, Known (F (j+1)) (d j))
    (lo : ∀ j < B, ∀ x, 0 ≤ d j x) (hi : ∀ j < B, ∀ x, d j x ≤ 1)
    (cap : ∀ x, ∑ j ∈ range B, d j x ≤ (K:ℝ)) :
    (∑ j ∈ range B, motion μ (d j) (Z B) (Z j)) ≤
      4 * (K+1:ℝ) * cost μ (Z B) (Z 0) := by
  have wt_bound : (∑ j ∈ range B, wt μ (d j) (Z B) (Z 0)) ≤
      (K:ℝ) * cost μ (Z B) (Z 0) := by
    unfold wt cost E
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_sum,← sum_mul,mul_left_comm (K:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
    exact mul_le_mul_of_nonneg_right (cap x)
      (kl_nn ((s.post B).prob x) ((s.post 0).prob x)
        (support full (s.post 0) (s.post B) (s.refines 0 B (by omega)) x))
  apply (sum_le_sum (s:=range B) (fun j hj => step_flag hμ full s (mem_range.mp hj)
    (hd j (mem_range.mp hj)) (lo j (mem_range.mp hj)) (hi j (mem_range.mp hj)))).trans
  rw [← mul_sum,sum_add_distrib,telescope s]
  linarith

#print axioms count_block
#print axioms drift_block
#print axioms entropy_total
end
end Batch2

