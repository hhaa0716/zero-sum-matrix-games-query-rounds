import Mathlib.Tactic

/-! Quantitative rigidity of two scalar values compatible with the same
history of k+1 local zero-sum games. The two mass budgets represent disjoint
row and column violations. -/
namespace Paper01.GridRigidity

open Finset
noncomputable section

def radius (k : ℕ) (δ : ℝ) := (3*(k:ℝ)+1)*((k:ℝ)+1)*δ

private theorem rounded (k l u δ w a b : ℝ) (hk : 0 < k) (hw : l ≤ w) (hwu : w ≤ u)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hd : 1 < k*(u-l)) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ea : u-w ≤ (1-w)*a+δ) (eb : w-l ≤ w*b+δ) :
    let e := min (w-l) (u-w)
    e ≤ k*((1-l)*a+u*b-(u-l)+3*δ) := by
  dsimp only
  let x := w-l
  let y := u-w
  have hx : 0 ≤ x := sub_nonneg.mpr hw
  have hy : 0 ≤ y := sub_nonneg.mpr hwu
  have hxy : x+y=u-l := by dsimp [x,y]; ring
  have wa : 0 ≤ w*a := mul_nonneg (hl.trans hw) ha
  have wb : 0 ≤ (1-w)*b := mul_nonneg (by linarith) hb
  have e1 : y ≤ a+δ := by dsimp [y]; nlinarith
  have e2 : x ≤ b+δ := by dsimp [x]; nlinarith
  have cert : 2*x*y ≤ (1-l)*a+u*b-(u-l)+3*δ := by
    have h1 := mul_nonneg hx (sub_nonneg.mpr e1)
    have h2 := mul_nonneg hy (sub_nonneg.mpr e2)
    have he := mul_nonneg (sub_nonneg.mpr (show x+y ≤ 1 by linarith)) hδ
    dsimp [x,y] at h1 h2 he ⊢
    nlinarith
  have mx : min x y ≤ k*(2*x*y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      have hc : 1 ≤ 2*k*y := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hc)]
    · rw [min_eq_right h]
      have hc : 1 ≤ 2*k*x := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hc)]
  exact mx.trans (mul_le_mul_of_nonneg_left cert hk.le)

private theorem count_close {k : ℕ} (hk : 0 < k) {l u δ : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1) (hδ : 0 ≤ δ) (hd : 1/(k:ℝ) < u-l)
    (w a b : Fin (k+1) → ℝ) (hw : ∀ i, l ≤ w i ∧ w i ≤ u)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i ≤ 1) (sb : ∑ i, b i ≤ 1)
    (ea : ∀ i, u-w i ≤ (1-w i)*a i+δ) (eb : ∀ i, w i-l ≤ w i*b i+δ) :
    ∃ q : ℕ, q ≤ k+1 ∧
      (q:ℝ)*(u-l) ≤ u+radius k δ ∧
      ((k:ℝ)+1-q)*(u-l) ≤ 1-l+radius k δ := by
  classical
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have slope : 1 < (k:ℝ)*(u-l) := by simpa [mul_comm] using (div_lt_iff₀ kpos).mp hd
  let e (i : Fin (k+1)) := min (w i-l) (u-w i)
  have ebound := Finset.sum_le_sum (s:=univ) (fun i _ =>
    rounded k l u δ (w i) (a i) (b i) kpos (hw i).1 (hw i).2 hl hu slope hδ (ha i) (hb i) (ea i) (eb i))
  have massA := mul_le_mul_of_nonneg_left sa (sub_nonneg.mpr (show l ≤ 1 by linarith [(hw 0).1,(hw 0).2]))
  have massB := mul_le_mul_of_nonneg_left sb (show 0 ≤ u by linarith [(hw 0).1,(hw 0).2])
  have esum : ∑ i, e i ≤ (3*(k:ℝ))*((k:ℝ)+1)*δ := by
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      nsmul_eq_mul] at ebound
    have left : (1-l)*(∑ i,a i)+u*(∑ i,b i)-((k:ℝ)+1)*(u-l) ≤ 0 := by nlinarith
    dsimp [e]
    nlinarith [mul_nonneg kpos.le (neg_nonneg.mpr left)]
  let H : Finset (Fin (k+1)) := univ.filter (fun i => u-w i ≤ w i-l)
  let f (i : Fin (k+1)) : ℝ := if i ∈ H then 1 else 0
  have sf : ∑ i, f i = (H.card:ℝ) := by
    simp [f]
  have hhigh (i : Fin (k+1)) : f i*(u-l) ≤ u*b i+e i+δ := by
    by_cases z : i∈H
    · have zi : u-w i ≤ w i-l := (Finset.mem_filter.mp z).2
      simp [f,z,e,min_eq_right zi]
      nlinarith [eb i,mul_nonneg (sub_nonneg.mpr (hw i).2) (hb i)]
    · have ez : 0 ≤ e i := le_min (sub_nonneg.mpr (hw i).1) (sub_nonneg.mpr (hw i).2)
      simp [f,z]
      nlinarith [mul_nonneg ((hl.trans (hw i).1).trans (hw i).2) (hb i)]
  have hlow (i : Fin (k+1)) : (1-f i)*(u-l) ≤ (1-l)*a i+e i+δ := by
    by_cases z : i∈H
    · have ez : 0 ≤ e i := le_min (sub_nonneg.mpr (hw i).1) (sub_nonneg.mpr (hw i).2)
      simp [f,z]
      nlinarith [mul_nonneg (sub_nonneg.mpr (((hw i).1.trans (hw i).2).trans hu)) (ha i)]
    · have zi : w i-l ≤ u-w i := by
        by_contra! bad
        exact z (Finset.mem_filter.mpr ⟨mem_univ _,bad.le⟩)
      simp [f,z,e,min_eq_left zi]
      nlinarith [ea i,mul_nonneg (sub_nonneg.mpr (hw i).1) (ha i)]
  have sh := Finset.sum_le_sum (s:=univ) (fun i _ => hhigh i)
  have sl := Finset.sum_le_sum (s:=univ) (fun i _ => hlow i)
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_one,sf] at sh sl
  refine ⟨H.card, by simpa using Finset.card_le_card (Finset.subset_univ H), ?_, ?_⟩ <;>
    dsimp [radius] <;> nlinarith

/-- Any two compatible values farther apart than 1/k are within the
indicated radius of consecutive multiples of 1/k. Raw phase values w
need not lie between the two candidate values. -/
theorem rigidity {k : ℕ} (hk : 0 < k) {l u δ : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1) (hδ : 0 ≤ δ) (hd : 1/(k:ℝ) < u-l)
    (small : radius k δ < 1/(k:ℝ))
    (w a b : Fin (k+1) → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (sa : ∑ i, a i ≤ 1) (sb : ∑ i, b i ≤ 1)
    (ea : ∀ i, u ≤ w i+(1-w i)*a i+δ) (eb : ∀ i, w i-w i*b i-δ ≤ l) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ k ∧ |u-q/(k:ℝ)| ≤ radius k δ ∧
      |l-((q:ℝ)-1)/(k:ℝ)| ≤ radius k δ := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have dpos : l ≤ u := by linarith [one_div_pos.mpr kp]
  let c (i : Fin (k+1)) := min u (max l (w i))
  have hc (i) : l ≤ c i ∧ c i ≤ u := ⟨le_min dpos (le_max_left ..),min_le_left ..⟩
  have ec (i) : u-c i ≤ (1-c i)*a i+δ ∧ c i-l ≤ c i*b i+δ := by
    rcases le_total (w i) l with e|e
    · simp [c,max_eq_left e,min_eq_right dpos]
      constructor
      · nlinarith [ea i,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (ha i).2)]
      · nlinarith [mul_nonneg hl (hb i).1]
    · rcases le_total (w i) u with e'|e'
      · simp [c,max_eq_right e,min_eq_right e']
        constructor <;> linarith [ea i,eb i]
      · simp [c,max_eq_right e,min_eq_left e']
        constructor
        · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (ha i).1]
        · nlinarith [eb i,mul_nonneg (sub_nonneg.mpr e') (sub_nonneg.mpr (hb i).2)]
  obtain ⟨q,hq,hh,hlo⟩ := count_close hk hl hu hδ hd c a b hc
    (fun i => (ha i).1) (fun i => (hb i).1) sa sb (fun i => (ec i).1) (fun i => (ec i).2)
  have inv : (k:ℝ)*(1/(k:ℝ)) = 1 := by field_simp
  have qq : 1 ≤ q := by
    by_contra! bad
    have z : q=0 := by omega
    subst q
    norm_num at hlo
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr hd.le)]
  have qk : q ≤ k := by
    by_contra! bad
    have z : q=k+1 := by omega
    subst q
    push_cast at hh
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr hd.le)]
  have qr : (1:ℝ) ≤ q := by exact_mod_cast qq
  have kr : (q:ℝ) ≤ k := by exact_mod_cast qk
  have tight1 := mul_nonneg (sub_nonneg.mpr hd.le) (show 0≤(q:ℝ) by positivity)
  have tight2 := mul_nonneg (sub_nonneg.mpr hd.le) (show 0≤(q:ℝ)-1 by linarith)
  have tight3 := mul_nonneg (sub_nonneg.mpr hd.le) (show 0≤(k:ℝ)+1-q by linarith)
  have tight4 := mul_nonneg (sub_nonneg.mpr hd.le) (show 0≤(k:ℝ)-q by linarith)
  refine ⟨q,qq,qk, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    simp only [div_eq_mul_inv] at * <;> nlinarith

#print axioms rigidity
end
end Paper01.GridRigidity
