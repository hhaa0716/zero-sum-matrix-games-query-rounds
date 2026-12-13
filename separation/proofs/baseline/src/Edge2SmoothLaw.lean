import Edge2Smooth
import Edge2Fair

/-! A smooth, positive column mixture. The independent-column exponential
estimate is applied to two signed constraints per row. -/
namespace Edge2
open Finset
open Real (exp)
noncomputable section
variable {n m k : ℕ} {s a π : ℝ} {H : Row m}
def columns (B : Board m n) : Board n m := fun j i => B i j

theorem columnsLaw (H : Row m) (s : ℝ) (F : Fin n → Row m → ℝ) :
    E (given n s H) (fun B => product F (columns B)) =
      ∏ j, E (colP s H) (F j) := by
  rw [← productE (fun _ : Fin n => colP s H) F]
  let e : Board m n ≃ Board n m := ⟨columns,columns,fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro B
  have eq : given n s H B = product (fun _ : Fin n => colP s H) (columns B) := by
    unfold given colP bits product columns
    rw [prod_comm]
  rw [eq];rfl

def certificate (s a : ℝ) (k : ℕ) (H : Row m) (i : Fin m) (B : Board m n) :=
  product (fun _ => tiltExp s a k H i) (columns B)
theorem certMean (hs : 0 < s) (hs' : s ≤ 1/32) (hk : (hits H).card ≤ k)
    (ha : a = 1 ∨ a = -1) (i : Fin m) (n : ℕ) :
    E (given n s H) (certificate s a k H i) ≤ exp (-(n:ℝ)*s^2/(16*drift s^k)) := by
  unfold certificate
  rw [columnsLaw,prod_const,card_univ,Fintype.card_fin]
  have pos : 0 ≤ E (colP s H) (tiltExp s a k H i) :=
    (colDist hs hs' H).nn (fun _ => (Real.exp_pos _).le)
  apply (pow_le_pow_left₀ pos (mgf hs hs' hk ha i) n).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  unfold scale
  ring

theorem certPos (s a : ℝ) (k : ℕ) (H : Row m) (i : Fin m) (B : Board m n) :
    0 < certificate s a k H i B :=
  by
    unfold certificate product tiltExp
    exact prod_pos (fun _ _ => Real.exp_pos _)

theorem certSmall (hs : 0 < s) (i : Fin m) {B : Board m n}
    (e : certificate s a k H i B < 1) :
    ∑ j, smoothed s k H (columns B j) * residual s a i (columns B j) < 0 := by
  unfold certificate product tiltExp at e
  rw [← Real.exp_sum,← mul_sum,Real.exp_lt_one_iff] at e
  exact neg_of_mul_neg_right e (scalePos hs _).le

theorem dominates (hn : 0 < n) (hs : 0 < s) (hs' : s ≤ 1/32)
    (H : Row m) (k : ℕ) (B : Board m n) :
    flag (failed s B) ≤ ∑ i, (certificate s 1 k H i B + certificate s (-1) k H i B) := by
  let T := fun i => certificate s 1 k H i B + certificate s (-1) k H i B
  have pt (i : Fin m) (_ : i ∈ univ) : 0 ≤ T i :=
    add_nonneg (certPos ..).le (certPos ..).le
  by_cases ok : (∑ i, T i) < 1
  · have no : ¬failed s B := by
      let : NeZero n := ⟨hn.ne'⟩
      let w := fun j => smoothed s k H (columns B j)
      let D := ∑ j, w j
      have wp (j : Fin n) : 0 < w j := smoothedPos hs hs' k _ _
      have dp : 0 < D := sum_pos (fun j _ => wp j) univ_nonempty
      let y := fun j => w j / D
      have d : Dist y := by
        refine ⟨fun j => div_nonneg (wp j).le dp.le,?_⟩
        unfold y
        simp only [div_eq_mul_inv,← sum_mul]
        exact mul_inv_cancel₀ dp.ne'
      apply not_not.mpr
      refine ⟨y,d,?_⟩
      intro i
      have le : T i < 1 := (single_le_sum pt (mem_univ i)).trans_lt ok
      have pt' (a : ℝ) (h : a = 1 ∨ a = -1) : a*(pay y (B i)-1/2) < s := by
        have cert : certificate s a k H i B < 1 := by
          unfold T at le
          rcases h with rfl|rfl <;> linarith [certPos s 1 k H i B,certPos s (-1) k H i B]
        have ne := certSmall hs i cert
        have eq : ∑ j, w j * residual s a i (columns B j) =
            D * (a*(pay y (B i)-1/2)-s) := by
          have e : D * pay y (B i) = ∑ j, w j * bit (B i j) := by
            unfold pay y
            rw [mul_sum]
            apply sum_congr rfl
            intro j _
            field_simp
          calc
            _ = a*((∑ j, w j*bit (B i j))-D*(1/2))-D*s := by
              unfold D
              rw [sum_mul,sum_mul,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
              apply sum_congr rfl
              intro j _
              unfold residual columns
              ring
            _ = _ := by rw [← e];ring
        change ∑ j, w j * residual s a i (columns B j) < 0 at ne
        rw [eq] at ne
        exact sub_neg.mp (neg_of_mul_neg_right ne dp.le)
      exact abs_le.mpr ⟨by linarith [pt' (-1) (Or.inr rfl)],by linarith [pt' 1 (Or.inl rfl)]⟩
    rw [flag_no no]
    exact sum_nonneg pt
  exact (flag_le _).trans (le_of_not_gt ok)

def smoothError (m n k : ℕ) (s π : ℝ) :=
  2 * (m:ℝ) * exp (-(n:ℝ)*s^2/(16*drift s^k)) + m*π/k

theorem smoothBound (hs : 0 < s) (hs' : s ≤ 1/32) (hπ : Strict π)
    (hk : 0 < k) (m : ℕ) (hn : 0 < n) :
    E (priorLaw m n s π) (fun B => flag (failed s B)) ≤ smoothError m n k s π := by
  unfold smoothError
  apply mixBound hs hs' hπ hk (by positivity)
  intro H hH
  have le := (givenDist hs hs' H n).mono (dominates hn hs hs' H k)
  rw [E_sum _ univ (fun (i : Fin m) (B : Board m n) =>
    certificate s 1 k H i B + certificate s (-1) k H i B)] at le
  apply le.trans
  have eh (i : Fin m) := add_le_add (certMean hs hs' hH (Or.inl rfl) i n)
    (certMean hs hs' hH (Or.inr rfl) i n)
  simp only [E_add]
  apply le_trans (sum_le_sum (fun i _ => eh i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms smoothBound
end
end Edge2
