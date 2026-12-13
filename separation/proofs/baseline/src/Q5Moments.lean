import Q5Risk
import Edge2Sample
import T4Draw

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

variable {b : ℝ}

theorem pilot_second {p f : Fin K → ℝ} (hp : Prob p)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hm : 0<m) (z : ℝ) :
    E (tuple m p) (fun u => (z+(Batch2.empirical (bag u) f - E p f))^2) ≤ z^2 + 1/m := by
  let g := fun i => f i - E p f
  have ez : E p g = 0 := by unfold g;rw [E_sub,E_const hp,sub_self]
  have eg : E p (fun i => g i^2) ≤ 1 := by
    apply le_trans _ (E_const hp 1).le
    apply E_mono hp
    intro i
    obtain ⟨a,c⟩ := avg_ok hp hf
    unfold g
    nlinarith [(hf i).1,(hf i).2]
  let μ := tuple m p
  have hμ : Prob μ := iid_prob hp _
  let y := fun u : Fin m → Fin K => ∑ j,g (u j)
  have coord (j : Fin m) : E μ (fun u => g (u j)) = 0 :=
    (Edge2.coord p g hp j).trans ez
  have ey : E μ y = 0 := by
    unfold y
    rw [E_sum]
    simp only [coord,sum_const_zero]
  have yy : E μ (fun u => (y u)^2) ≤ m :=
    (Edge2.variance (P:=p) (f:=g) hp ez m).trans_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) eg)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have eq (u : Fin m → Fin K) :
      (z+(Batch2.empirical (bag u) f - E p f))^2 =
      z^2+(2*z/m)*y u + (1/(m:ℝ)^2)*(y u)^2 := by
    simp only [emp_eq,y,g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp;ring
  change E μ _ ≤ _
  simp only [eq]
  rw [E_add,E_add,E_const hμ,E_mul,E_mul,ey,mul_zero,add_zero]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left yy (by positivity : 0 ≤ 1/(m:ℝ)^2)).trans_eq
    (by field_simp)

def stride (ℓ : ℕ) (b : ℝ) := ⌈128*ℓ^2*b⌉₊

theorem stride_hi {ℓ : ℕ} (hl : 0<ℓ) (hb : 1≤b) :
    (stride ℓ b:ℝ) ≤ 129*ℓ^2*b := by
  have p : 0<b := by linarith
  have hh : (stride ℓ b:ℝ) < 128*ℓ^2*b+1 := Nat.ceil_lt_add_one (by positivity)
  have y : 1 ≤ (ℓ:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hl)
  linarith [one_le_mul_of_one_le_of_one_le y hb]

theorem test_tails [Fintype X] {p f : X → ℝ} (hp : Prob p)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) {ℓ : ℕ} (hl : 0<ℓ) (hb : 1≤b) (z : ℝ) :
    let F := fun a : Fin (stride ℓ b) → X => 1/2 < ℓ*Batch2.empirical (bag a) f-z
    (ℓ*E p f-z ≤ 1/4 → E (tuple (stride ℓ b) p) (fun a => mark (F a)) ≤ shrink b) ∧
    (3/4 < ℓ*E p f-z → E (tuple (stride ℓ b) p) (fun a => mark (¬ F a)) ≤ shrink b) := by
  intro F
  let r := stride ℓ b
  have bp : 0<b := by linarith
  have lp : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hl
  have rp : 0<r := Nat.ceil_pos.mpr (by positivity)
  have step : 128*ℓ^2*b ≤ (r:ℝ) := Nat.le_ceil _
  have target : (16*ℓ*b)^2/(8*r) - 4*b ≤ -2*b := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right step bp.le,show 0 ≤ (ℓ:ℝ)^2*b^2 by positivity]
  constructor
  · intro h
    apply le_trans _ (exp_monotone target)
    apply chernoff hp hf rp
    intro a
    dsimp only [mark,F]
    split
    · rename_i y
      exact Or.inr ⟨rfl,by linarith only [mul_le_mul_of_nonneg_left h bp.le,
        mul_lt_mul_of_pos_left y bp]⟩
    exact Or.inl rfl
  intro h
  rw [← neg_sq (16*ℓ*b)] at target
  apply le_trans _ (exp_monotone target)
  apply chernoff hp hf rp
  intro a
  dsimp only [mark,F]
  split
  · rename_i y
    exact Or.inr ⟨rfl,by linarith only [mul_lt_mul_of_pos_left h bp,
      mul_le_mul_of_nonneg_left (le_of_not_gt y) bp.le]⟩
  exact Or.inl rfl

#print axioms pilot_second
#print axioms test_tails
end
end Review

