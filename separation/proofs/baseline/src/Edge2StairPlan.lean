import Edge2StairCoverage
import Edge2StairRow

/-! A plan records a bound on the accumulated set size at each stage.
The conclusion of the recursion is a bound on the mass of their union.
The choice of a row at each stage depends only on the terminal history. -/
namespace Edge2.Coarse.Stair
open Finset
noncomputable section
variable {n m d D L R t : ℕ} {r : Rates} {u v : ℝ}
variable {h : History m n} {B : Board m n} {y : Vec n}

inductive Plan (r : Rates) (d D : ℕ) : ℕ → ℕ → Prop
  | done {R : ℕ} (bound : R ≤ D) : Plan r d D 0 R
  | more {R t L : ℕ} (ht : 0 < t) (cost : 8*(d:ℝ) ≤ t*r.p^R)
      (rest : Plan r d D L (R+t)) : Plan r d D (L+1) R

theorem Plan.le (pl : Plan r d D L R) : R ≤ D := by
  induction pl with
  | done bound => exact bound
  | more _ _ _ ih => omega

def lightRow (v : ℝ) (D : ℕ) (y : Vec n) (a : State n) :=
  a.seen.card ≤ D ∧ ∑ j ∈ zeroes a, y j < v
def countLight (v : ℝ) (D : ℕ) (y : Vec n) (h : History m n) :=
  ∑ i, flag (lightRow v D y (h i))
theorem rowHeavy (hr : OK r) (hd : 0 < d) (hB : density r h B ≠ 0)
    (dense : thick r D B) (cash : 2*risk d h < (m:ℝ))
    (few : countLight v D y h < m*r.p^D/8)
    {S : Finset (Fin n)} (hs : S.card ≤ R) (ht : 0 < t)
    (cost : 8*(d:ℝ) ≤ t*r.p^R) (htd : R+t ≤ D) :
    ∃ i, Disjoint S (zeroes (h i)) ∧ (h i).seen.card ≤ t ∧
      v ≤ ∑ j ∈ zeroes (h i), y j := by
  by_contra! no
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have le (i : Fin m) : ones S (B i) ≤ flag (lightRow v D y (h i)) + count t (h i) := by
    by_cases h1 : ∀ j ∈ S, B i j = true
    · rw [ones,flag_yes h1]
      by_cases low : (h i).seen.card ≤ t
      · have disj : Disjoint S (zeroes (h i)) := by
          apply disjoint_left.mpr
          intro j jS jZ
          obtain ⟨seen,zero⟩ := mem_filter.mp jZ
          have eq := cached seen hB
          rw [h1 j jS,zero] at eq
          contradiction
        rw [flag_yes (show lightRow v D y (h i) from ⟨by omega,no i disj low⟩)]
        exact le_add_of_nonneg_right (countNN ..)
      have h1 : 1 ≤ count t (h i) := (le_div_iff₀ tp).mpr (by
        rw [one_mul]; exact_mod_cast (le_of_not_ge low))
      exact le_add_of_nonneg_of_le (flag_nn _) h1
    rw [ones,flag_no h1]
    exact add_nonneg (flag_nn _) (countNN ..)
  have bound := sum_le_sum (s:=univ) (fun i _ => le i)
  rw [sum_add_distrib] at bound
  change common B S ≤ countLight v D y h + risk t h at bound
  have exp1 := pow_le_pow_of_le_one hr.hp.1.le hr.hp.2.le hs
  have exp2 := pow_le_pow_of_le_one hr.hp.1.le hr.hp.2.le (show R ≤ D by omega)
  have td : risk t h * t = risk d h * d := by
    unfold risk count
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun i _ => by rw [div_mul_cancel₀ _ tp.ne',div_mul_cancel₀ _ dp.ne']
  have tiny : risk t h ≤ m*r.p^R/16 := by
    apply (mul_le_mul_iff_left₀ tp).mp
    rw [td]
    linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right cash.le dp.le]
  have good := dense S (by omega)
  linarith only [bound,few,good,tiny,
    mul_le_mul_of_nonneg_left exp1 (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left exp2 (Nat.cast_nonneg (α:=ℝ) m),
    show 0 ≤ m*r.p^R by have e := hr.hp.1;positivity]

theorem grow (hr : OK r) (hd : 0 < d) (hB : density r h B ≠ 0)
    (dense : thick r D B) (cash : 2*risk d h < (m:ℝ))
    (few : countLight v D y h < m*r.p^D/8) (pl : Plan r d D L R)
    (S : Finset (Fin n)) (hs : S.card ≤ R) :
    ∃ T : Finset (Fin n), T.card ≤ D ∧
      (∑ j ∈ S, y j) + L*v ≤ ∑ j ∈ T, y j := by
  induction pl generalizing S with
  | done hD => exact ⟨S,hs.trans hD,by simp⟩
  | @more R t L ht cost rest ih =>
    obtain ⟨i,hdisj,hsize,mass⟩ := rowHeavy hr hd hB dense cash few hs ht cost rest.le
    have hZ : (zeroes (h i)).card ≤ t := (card_filter_le _ _).trans hsize
    obtain ⟨T,tD,e⟩ := ih (S ∪ zeroes (h i)) (by rw [card_union_of_disjoint hdisj];omega)
    rw [sum_union hdisj] at e
    exact ⟨T,tD,by push_cast;linarith⟩
#print axioms grow
end
end Edge2.Coarse.Stair