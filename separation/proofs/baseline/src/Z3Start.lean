import S3Sampling
import Z3Facts

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

theorem start_budget (u : Seed P) : raw P 0 (beginGame P u) ≤ 1/16 := by
  have a : wt P (beginGame P u) = 2*n := by simp [wt,beginGame,init]
  have b : err P (beginGame P u) = 2*n := by simp [err,beginGame,init]
  have c : neg P (beginGame P u) = 0 := by simp [neg,beginGame,init]
  have y : (beginGame P u).cost = 0 := rfl
  have m := P.mp
  have z := P.np
  have l : 2*n/limit n M ≤ (1:ℝ)/64 := by
    unfold limit
    field_simp
    nlinarith [P.m]
  have f : mult P 0=1 := by simp [mult]
  have u' : (M:ℝ)/(64*M) = 1/64 := by field_simp
  simp only [raw,a,b,c,y,Nat.cast_zero,sub_zero,f,mul_one,zero_div,u']
  linarith

theorem initial_cover {J : ℕ} (p : Grid n J → ℝ) (hp : Prob p) :
    ∃ x : Match P, (see P x).cost = 0 ∧ (∀ a : Grid n J, Reach P (board a) 0 x) ∧
      E p (fun a => credit P (board a) 0 x) ≤ 1/8 := by
  obtain ⟨u,e⟩ := seed_good P p hp (fun a => basis P (board a))
  let bad (a : Grid n J) : ℝ := if Covers P (board a) u then 0 else 1
  have q : E p bad ≤ 1/16 := by
    refine le_trans (E_mono hp ?_) e
    intro a
    unfold bad Covers
    split_ifs <;> exact le_rfl
  refine ⟨beginGame P u,rfl,fun a => .start u,?_⟩
  have f : E p (fun a => bad a + 1/16) ≤ 1/8 := by
    rw [E_add,E_const hp]
    linarith
  refine le_trans (E_mono hp ?_) f
  intro a
  by_cases k : Covers P (board a) u
  · rw [credit,if_pos ⟨k,not_false⟩,show bad a = 0 from if_pos k,zero_add]
    exact start_budget P u
  rw [credit,if_neg (fun g => k g.1),show bad a=1 from if_neg k]
  norm_num

#print axioms initial_cover
#print axioms start_budget
end
end Thin

