import Z3Facts

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def startset (u : Seed P) := univ.filter (fun i => initial P u i=true)
def noisy (x : Match P) := univ.filter (fun i => P.H ≤ (x.X i).e)

theorem start_card (u : Seed P) : ((startset P u).card:ℝ) ≤ 4*n*P.p := by
  have mp := P.mp
  have mn : M ≤ n := by
    exact_mod_cast (le_trans (le_self_pow₀ (show 1 ≤ (M:ℝ) by linarith [P.m])
      (by decide : 6 ≠ 0)) P.size)
  have pos : 0 < n/M := Nat.div_pos mn (Nat.cast_pos.mp mp)
  let z : Bool × Fin (n/M) → Label n := fun b => (b.1,b.2.castLE (Nat.div_le_self _ _))
  have a : startset P u ⊆ (univ.image z) ∪ (univ.image u) := by
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [initial,decide_eq_true_eq] at h
    rcases h with h|(h|⟨j,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(i.1,⟨0,pos⟩),mem_univ _,Prod.ext rfl h.symm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(i.1,⟨i.2.val,h⟩),mem_univ _,Prod.ext rfl (Fin.ext rfl)⟩)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have k := (card_le_card a).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at k
  have e : ((startset P u).card:ℝ) ≤ 2*((n/M:ℕ):ℝ)+P.L := by exact_mod_cast k
  have u : ((n/M:ℕ):ℝ)*M ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
  have b : ((n/M:ℕ):ℝ) ≤ n*P.p := le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left P.pm P.np.le]) mp
  linarith [P.hi]

omit [NeZero n] in
theorem noisy_card {x : Match P} {t : ℕ}
    (ht : t≤M) (b : err P x ≤ limit n M * mult P t) :
    ((noisy P x).card:ℝ) ≤ n*P.p := by
  have e : ((noisy P x).card:ℝ) * exp (P.l*P.H) ≤ err P x := by
    calc
      _ = ∑ _i ∈ noisy P x, exp (P.l * P.H) := by simp
      _ ≤ ∑ i ∈ noisy P x, exp (P.l*(x.X i).e) := sum_le_sum fun i hi =>
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 P.ld.le)
      _ ≤ err P x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
  apply le_of_mul_le_mul_right _ (exp_pos (P.l*P.H))
  apply le_trans (e.trans b)
  have m := P.mp
  have big : (M:ℝ)^2 ≤ P.p*M^8 := by
    calc
      _ ≤ (M:ℝ)^7 := pow_le_pow_right₀ (by linarith [P.m]) (by decide)
      _ ≤ P.p*M^8 := by linarith [mul_le_mul_of_nonneg_right P.pm (pow_nonneg m.le 7)]
  calc
    _ ≤ n * (P.p*M^8) * mult P t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big P.np.le) (mult_pos P t).le
    _ = n*P.p*((M:ℝ)^8*mult P t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mult_err P ht) (by have := P.hp; positivity)

variable {P} {J t : ℕ} {x : Match P} {a : Grid n J}
theorem Reach.enough (r : Reach P (board a) t x) (h : 0<J) (ht : t≤M)
    (b : raw P t x < 1) (alive : ¬ x.dead) (cv : Covers P (board a) x.seed) :
    ((heated P x).card:ℝ) ≤ (M:ℝ)^4 ∧ ((active (see P x)).card:ℝ) ≤ 6*n*P.p := by
  have small : ((heated P x).card:ℝ) ≤ (M:ℝ)^4 := by
    apply r.few ht cv
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro e
    have on := (mem_filter.mp hi).2
    rw [r.exclusion h ht b alive i e] at on
    contradiction
  refine ⟨small,?_⟩
  have u : active (see P x) ⊆ (startset P x.seed ∪ heated P x) ∪ noisy P x := by
    intro i hi
    have e : (x.X i).on=true := (mem_filter.mp hi).2
    by_cases j : initial P x.seed i=true
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,j⟩))
    by_cases k : (x.X i).hot=true
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,k⟩))
    have v := r.valid h i
    rw [Bool.eq_false_iff.mpr j] at v
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,false_alarm v P.hh (Bool.eq_false_iff.mpr k) e⟩)
  have c := (card_le_card u).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have y := (Nat.cast_le (α:=ℝ)).mpr c
  push_cast at y
  linarith [P.first,start_card P x.seed,noisy_card P ht (r.pieces h ht b).2.1]

omit [NeZero n] in
theorem cost_one (v : ShowGame n) (c : Cell n) (e : ((active v).card:ℝ) ≤ 6*n*P.p) :
    P.p*((readset v (c,true)).card:ℝ) + (1-P.p)*((readset v (c,false)).card:ℝ) ≤ 10*n*P.p := by
  have full : ((readset v (c,true)).card:ℝ) ≤ 2*n+1 := by
    simp only [readset,if_true]
    have h := (card_insert_le c (univ.image (hit c))).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_univ,label_card] at h
    exact_mod_cast h
  have part : ((readset v (c,false)).card:ℝ) ≤ ((active v).card:ℝ)+1 := by
    simp only [readset,Bool.false_eq_true,if_false]
    exact_mod_cast (card_insert_le c ((active v).image (hit c))).trans (Nat.add_le_add_right card_image_le 1)
  linarith [mul_le_mul_of_nonneg_left full P.hp.le,
    mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (readset v (c,false)).card)
      (show 1-P.p ≤ 1 by linarith [P.hp]),P.one,P.pu]

#print axioms Reach.enough
#print axioms cost_one
end
end Thin

