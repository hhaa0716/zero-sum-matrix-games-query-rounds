import Edge2Shatter
import Edge2Spread

/-! Anonymous column signs under the fair product and an exact finite
probability bound for separation from the origin. -/
namespace Edge2
open Finset
noncomputable section
variable {m n : ℕ} {s : ℝ}

def fair (m n : ℕ) : Board m n → ℝ := product (fun _ => ordinary n)
def fairError (m n : ℕ) :=
  ((∑ k ∈ Iic m, n.choose k : ℕ):ℝ) / (2:ℝ)^n

theorem fairDist (m n : ℕ) : Dist (fair m n) :=
  productDist (fun _ => bitsDist (fun _ => halfReg.valid))
theorem fairConst (B : Board m n) :
    fair m n B = ((1/2:ℝ)^n)^m := by
  have e (b : Bool) : atom (1/2) b = 1/2 := by cases b <;> norm_num [atom]
  simp only [fair,ordinary,product,bits,e,prod_const,card_univ,Fintype.card_fin]
theorem colorInv (S : Finset (Fin n)) : Function.Involutive (fun B : Board m n => color B S) := by
  intro B
  funext i j
  by_cases h : j ∈ S <;> simp [color,h]

theorem fairInvariant (S : Finset (Fin n)) (f : Board m n → ℝ) :
    E (fair m n) (fun B => f (color B S)) = E (fair m n) f := by
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ (colorInv S))
  intro B
  rw [fairConst,fairConst]
  rfl

theorem fairBound (hs : 0 ≤ s) (m n : ℕ) :
    E (fair m n) (fun B => flag (failed s B)) ≤ fairError m n := by
  let F (S : Finset (Fin n)) (B : Board m n) := flag (failed s (color B S))
  let C : ℝ := ((∑ k ∈ Iic m, n.choose k : ℕ):ℝ)
  have point (B : Board m n) : ∑ S, F S B ≤ C := by
    let G := patterns (column B)
    have h : ∑ S, F S B ≤ ∑ S, flag (S ∈ G) := by
      apply sum_le_sum
      intro S _
      by_cases no : failed s (color B S)
      · have hm : S ∈ G := strictSigns B hs S no
        rw [flag_yes hm]
        exact flag_le _
      unfold F
      rw [flag_no no]
      exact flag_nn _
    apply h.trans
    have eq : ∑ S, flag (S ∈ G) = (G.card : ℝ) := by
      have id (S : Finset (Fin n)) : flag (S ∈ G) = if S ∈ G then 1 else 0 := by
        by_cases e : S ∈ G <;> simp [flag,e]
      simp only [id,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [eq]
    exact Nat.cast_le.mpr (countPatterns _)
  have e := (fairDist m n).mono point
  have eq (S : Finset (Fin n)) :
      E (fair m n) (F S) = E (fair m n) (fun B => flag (failed s B)) :=
    fairInvariant S (fun B : Board m n => flag (failed s B))
  rw [E_sum _ univ F,(fairDist m n).const] at e
  simp only [eq,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  unfold fairError
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact e

theorem transfer {α : Type} [Fintype α] {P Q L : α → ℝ} (hP : Dist P)
    (h : ∀ x, P x * L x = Q x) (F : α → Prop) :
    (E Q (fun x => flag (F x)))^2 ≤
      E P (fun x => L x ^ 2) * E P (fun x => flag (F x)) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (hP.1 _) (sq_nonneg _)
  · exact fun x _ => mul_nonneg (hP.1 _) (flag_nn _)
  · intro x _
    apply le_of_eq
    dsimp only
    rw [← h x]
    by_cases e : F x
    · rw [flag_yes e];ring
    · rw [flag_no e];ring

#print axioms fairBound
#print axioms transfer
end
end Edge2
