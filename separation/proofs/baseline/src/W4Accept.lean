import W4Base

/-! Acceptance rates for product candidates drawn at the beginning of
a block. The denominator includes even inactive labels, each with weight
one, so a label first admitted mid-block still lies in the support. -/
namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

theorem side_pos (v : ShowGame n) (hs : ∀ i,1 ≤ (v.labels i).w) (b : Bool) :
    0 < sideSum v b :=
  sum_pos (fun i _ => zero_lt_one.trans_le (hs (b,i))) univ_nonempty
theorem base_prob (v : ShowGame n) (hs : ∀ i,1 ≤ (v.labels i).w) :
    Prob (baseProb v) := by
  have h := side_pos v hs
  have norm (b : Bool) : ∑ i : Fin n, (v.labels (b,i)).w / sideSum v b = 1 := by
    rw [← sum_div];exact div_self (h b).ne'
  constructor
  · intro c
    exact mul_nonneg (div_nonneg (zero_le_one.trans (hs _)) (h _).le)
      (div_nonneg (zero_le_one.trans (hs _)) (h _).le)
  unfold baseProb
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,norm,mul_one]

omit [NeZero n] in
theorem weight_bound (U : BlockParam P) (v v' : ShowGame n)
    (hs : ∀ i,1 ≤ (v.labels i).w)
    (lower : ∀ i,(v.labels i).on=true → (v.labels i).w ≤ mass v' i * U.G)
    (hm : ∀ i, 0 ≤ mass v' i)
    (off : ∀ i,(v.labels i).on=false → (v.labels i).w=1)
    (b : Bool) (count : (n:ℝ) ≤ 2*M*((univ.filter (fun i : Fin n =>
      (v.labels (b,i)).on=true)).card:ℝ)) :
    sideSum v b ≤ 2*M*((∑ i : Fin n, mass v' (b,i))*U.G) := by
  let X (i : Fin n) : ℝ := if (v.labels (b,i)).on then 1 else 0
  have card : ∑ i, X i = ((univ.filter (fun i : Fin n =>
      (v.labels (b,i)).on=true)).card:ℝ) := by simp [X]
  rw [← card] at count
  have h (i : Fin n) :
      X i ≤ mass v' (b,i)*U.G ∧ (v.labels (b,i)).w + X i ≤ mass v' (b,i)*U.G + 1 := by
    by_cases e : (v.labels (b,i)).on=true
    · have w := lower (b,i) e
      simp only [X,e,if_true]
      exact ⟨(hs _).trans w,add_le_add w le_rfl⟩
    have w := off (b,i) (Bool.eq_false_iff.mpr e)
    have nn := mul_nonneg (hm (b,i)) U.g_pos.le
    simp only [X,if_neg e]
    exact ⟨nn,by linarith⟩
  have a := sum_le_sum (s:=univ) (fun i _ => (h i).1)
  have c := sum_le_sum (s:=univ) (fun i _ => (h i).2)
  rw [← sum_mul] at a
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at c
  unfold sideSum
  linarith only [c,count,mul_le_mul_of_nonneg_left a
    (show 0 ≤ 2*(M:ℝ)-1 by linarith [P.m])]

theorem accepted_side (U : BlockParam P) (v v' : ShowGame n)
    (hs : ∀ i,1 ≤ (v.labels i).w)
    (lower : ∀ i,(v.labels i).on=true → (v.labels i).w ≤ mass v' i * U.G)
    (hm : ∀ i, 0 ≤ mass v' i)
    (off : ∀ i,(v.labels i).on=false → (v.labels i).w=1)
    (b : Bool) (count : (n:ℝ) ≤ 2*M*((univ.filter (fun i : Fin n =>
      (v.labels (b,i)).on=true)).card:ℝ)) :
    1/(2*M*U.G^2) ≤ ∑ i : Fin n, mass v' (b,i)/(sideSum v b*U.G) := by
  have m := P.mp
  have g := U.g_pos
  have h := side_pos v hs b
  rw [← sum_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (weight_bound U v v' hs lower hm off b count) g.le]

theorem accept_ok (U : BlockParam P) (v v' : ShowGame n)
    (hs : ∀ i,1 ≤ (v.labels i).w)
    (hi : ∀ i,mass v' i ≤ (v.labels i).w*U.G)
    (lower : ∀ i,(v.labels i).on=true → (v.labels i).w ≤ mass v' i * U.G)
    (hm : ∀ i, 0 ≤ mass v' i)
    (off : ∀ i,(v.labels i).on=false → (v.labels i).w=1)
    (count : ∀ b : Bool, (n:ℝ) ≤ 2*M*((univ.filter (fun i : Fin n =>
      (v.labels (b,i)).on=true)).card:ℝ)) :
    Prob (baseProb v) ∧
    (∀ c, 0≤accept U v v' c ∧ accept U v v' c ≤1) ∧
    (U.δ ≤ ∑ c,baseProb v c * accept U v v' c) ∧
    ∀ A : Board n, ∑ c,baseProb v c * accept U v v' c *
      (∑ i, gain A c i * mass v' i) = 0 := by
  have p := side_pos v hs
  have h (i : Label n) : 0 < (v.labels i).w := zero_lt_one.trans_le (hs i)
  have g := U.g_pos
  have m := P.mp
  have nn (i) : 0≤mass v' i / ((v.labels i).w*U.G) :=
    div_nonneg (hm _) (mul_pos (h i) g).le
  have le (i) : mass v' i / ((v.labels i).w*U.G) ≤ 1 :=
    (div_le_one (mul_pos (h i) g)).mpr (hi i)
  have id (c : Cell n) : baseProb v c * accept U v v' c =
      (mass v' (true,c.1)/(sideSum v true*U.G)) *
      (mass v' (false,c.2)/(sideSum v false*U.G)) := by
    have a := h (true,c.1)
    have b := h (false,c.2)
    unfold baseProb accept
    field_simp
  refine ⟨base_prob v hs,fun c => ⟨mul_nonneg (nn _) (nn _),
    mul_le_one₀ (le _) (nn _) (le _)⟩,?_,?_⟩
  · simp only [id,Fintype.sum_prod_type,← mul_sum,← sum_mul]
    have a := accepted_side U v v' hs lower hm off true (count true)
    have b := accepted_side U v v' hs lower hm off false (count false)
    have z : U.δ ≤ 1/(2*M*U.G^2)^2 := (le_div_iff₀ (by positivity)).mpr U.low
    rw [show 1/(2*M*U.G^2)^2=(1/(2*M*U.G^2))*(1/(2*M*U.G^2)) by ring] at z
    exact z.trans (mul_le_mul a b (by positivity) ((le_of_lt (by positivity)).trans a))
  intro A
  let k := (sideSum v true*U.G)*(sideSum v false*U.G)
  calc
    _ = (∑ c : Cell n, mass v' (true,c.1)*mass v' (false,c.2) *
          (∑ i, gain A c i * mass v' i))/k := by
      rw [sum_div]
      apply sum_congr rfl
      intro c _
      rw [id,div_mul_div_comm,div_mul_eq_mul_div]
    _ = 0 := by rw [cell_zero,zero_div]
#print axioms accept_ok
end
end Thin