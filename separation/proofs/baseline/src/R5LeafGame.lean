import R5Leaf
import R5Chain

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable (C : Fin n → Fin r → Fin z) (I : Fin r → Fin n) (W : Fin r → Fin z)

open Paper01.Upper.IntervalSolver

theorem leafStrong (j : Fin r) (A : Board n) (h : 0 < (law p (fake C I W j)).wt A) :
    1/(r:ℝ) ≤ value A := by
  let S := univ.image I
  have seen (l) : I l ∈ S := mem_image_of_mem I (mem_univ l)
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,seen j⟩)
  have sr : (S.card:ℝ) ≤ r := by
    exact_mod_cast (show S.card ≤ r by simpa using (card_image_le (s:=univ) (f:=I)))
  let x : Mix (Fin n) := ⟨fun i => if i∈S then 1/(S.card:ℝ) else 0,
    fun i => by dsimp only;split <;> positivity,by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ sp.ne']⟩
  apply (bounds_value (x:=x) ?_ (bounds01 A x).2).1
  intro b
  obtain ⟨l,g⟩ := covered C I W j b
  have a : A (I l,b)=true := by
    by_contra e
    have z0 : (law p (fake C I W j)).wt A = 0 := by
      unfold law Law.joint
      exact prod_eq_zero (mem_univ (I l,b)) (by simp [g,coin,e])
    exact h.ne' z0
  apply le_trans (one_div_le_one_div_of_le sp sr)
  unfold mean
  refine le_trans ?_ (single_le_sum (f:=fun i => x.val i * table A i b) ?_ (mem_univ (I l)))
  · simp [x,seen,table,a,Matched.val]
  · intro i _
    exact mul_nonneg (x.property.1 i) (by unfold table Matched.val; split <;> norm_num)

theorem separate [NeZero n] (hp : 0<p) (hu : p≤1/2) {m : ℕ}
    (big : largeLeaf C m) (sharp : (n:ℝ)*exp (-((m:ℝ)*(p^2/8))) ≤ 1/32)
    (gap : 2*p+s < 1/(r:ℝ)) (j : Fin r) (hj : j.val+1=r)
    (ask : RuleB n) (out : Hist n→ℝ) (R : ℕ) :
    (law p (past C I W r)).E (win ask out s R) +
    (law p (fake C I W j)).E (win ask out s R) ≤
    1 + 1/32 + (law p (fake C I W j)).E (fun A =>
      flag (touch (hidden C I W j) (history ask R A))) := by
  let f := fun x => out x ≤ 2*p+s/2
  have a := switch hp (by linarith) _ _ _ (past_le C I W j) (diff_fake C I W j) ask R f
  have b := leafTail C I W hp hu big sharp
  have w : (law p (past C I W r)).E (win ask out s R) ≤
      (law p (past C I W r)).E (fun A => flag (f (history ask R A))) +
      (law p (past C I W r)).E (fun A => flag (2*p < value A)) := by
    rw [←Law.add]
    apply Law.mono
    intro A
    have v := le_abs_self (out (history ask R A)-value A)
    unfold win f flag
    split_ifs <;> linarith
  have g : (law p (fake C I W j)).E (win ask out s R) +
      (law p (fake C I W j)).E (fun A => flag (f (history ask R A))) ≤ 1 := by
    rw [←Law.add]
    apply le_trans _ (Law.const (law p (fake C I W j)) 1).le
    apply Law.mono_on
    intro A h
    have v := neg_le_abs (out (history ask R A)-value A)
    have l := leafStrong C I W j A h
    unfold win f flag
    split_ifs <;> linarith
  have eq : past C I W (j.val+1) = past C I W r := congrArg (past C I W) hj
  rw [eq] at a
  linarith only [a,b,w,g]

theorem tapeBound [NeZero n] [NeZero z] (C : Fin n → Fin (r+1) → Fin z)
    (hp : 0<p) (hu : p≤1/2) (hd : 0<d) {m : ℕ}
    (big : largeLeaf C m) (sharp : (n:ℝ)*exp (-((m:ℝ)*(p^2/8))) ≤ 1/32)
    (gap : 2*p+s < 1/(↑(r+1:ℕ):ℝ)) {u : ℝ} (lev : ∀ b ≤ k, (limit p d b:ℝ) ≤ u)
    (hr : R ≤ (r+1)*k) (ask : RuleB n) (out : Hist n→ℝ) :
    (family p (fun I W => past C I W (r+1))).E (win ask out s R) +
    (family p (fun I W => fake C I W (Fin.last r))).E (win ask out s R) ≤
    1+1/32 + ((∑ j, bill C ask p d R j) + (↑(r+1:ℕ):ℝ)*((z:ℝ)⁻¹*u)) := by
  apply le_trans _ (add_le_add le_rfl (chain ask C hp (by linarith) hd lev hr))
  unfold exposure
  rw [family_E,family_E,←avg_const (r:=r+1) (n:=n) (z:=z) (1+1/32),←avg_add,←avg_add]
  exact avg_le fun I W => separate C I W hp hu big sharp gap (Fin.last r) rfl ask out R

#print axioms leafStrong
#print axioms separate
#print axioms tapeBound
end
end RoundBudget

