import GapMaskProbe

/-! A binary board with a public complementary pair.  The exact local gap of
the fixed candidate is the excess of the largest row mean times the tail cap. -/
namespace Paper01.GapScalarBoard
open Finset GapCutLocal FrontBlind FrontCover Upper.DenseTransfer GapMaskProbe
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {H : ℕ}

def board (S : Set I) (b : I) (g : J → Bool) (X : I → J → Bool) (i : I) (j : J) : ℝ :=
  if i ∈ S then (if g j = decide (i ≠ b) then 1 else 0)
  else if X i j then 1 else 0

omit [Fintype I] [Fintype J] in
theorem binary (S : Set I) (b : I) (g : J → Bool) (X : I → J → Bool) :
    Binary (board S b g X) := by
  intro i j
  unfold board
  split <;> split <;> simp

def gaps (A : I → J → ℝ) (P : Fin (H+1) → Set I) (Q : Fin (H+1) → Set J)
    (c : Fin (H+1) → ℝ) (p : I → ℝ) (q : J → ℝ) : Set ℝ :=
  {z | ∃ u ∈ poly P c, ∃ v ∈ poly Q c, pay A u q - pay A p v = z}

private theorem blend_dot (i j : I) (t : ℝ) (f : I → ℝ) :
    dot (blend i j t) f = (1-t)*f i+t*f j := by
  simp [dot,blend,atom,add_mul,ite_mul,sum_add_distrib]

private theorem half_local (P : Fin (H+1) → Set I) (hm : Monotone P)
    {a b : I} (ha : a ∈ P 0) (hb : b ∈ P 0) {c : Fin (H+1) → ℝ} (hc : ∀ k, 0 ≤ c k) :
    blend a b (1/2) ∈ poly P c := by
  refine ⟨⟨fun i => ?_,?_⟩, ?_⟩
  · unfold blend atom
    split <;> split <;> norm_num
  · norm_num [blend,atom,sum_add_distrib]
  · intro k
    have ha' := hm (Fin.zero_le k) ha
    have hb' := hm (Fin.zero_le k) hb
    simpa [outside,blend,atom,sum_add_distrib,ha',hb'] using hc k

omit [Fintype I] in
theorem core_mean {S : Set I} {b i : I} {g : J → Bool} {X : I → J → Bool} {q : J → ℝ}
    (hi : i ∈ S) (hq : q ∈ stdSimplex ℝ J)
    (hg : dot q (fun j => if g j then 1 else 0) = 1/2) :
    dot q (board S b g X i) = 1/2 := by
  by_cases eq : i = b
  · subst i
    have comp (j : J) :
        board S b g X b j = 1 - (if g j then 1 else 0) := by
      cases h : g j <;> simp [board,hi,h]
    unfold dot at hg ⊢
    simp only [comp,mul_sub,mul_one,sum_sub_distrib,hq.2,hg]
    norm_num
  · have same (j : J) : board S b g X i j = (if g j then 1 else 0) := by
      cases h : g j <;> simp [board,hi,eq,h]
    simpa only [dot,same] using hg

private theorem all_columns {S : Set I} {a b : I} {g : J → Bool} {X : I → J → Bool}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) {v : J → ℝ} (hv : v ∈ stdSimplex ℝ J) :
    pay (board S b g X) (blend a b (1/2)) v = 1/2 := by
  have h (j : J) : board S b g X a j + board S b g X b j = 1 := by
    cases e : g j <;> simp [board,ha,hb,hne,e]
  have total : dot v (board S b g X a) + dot v (board S b g X b) = 1 := by
    simp only [dot,← sum_add_distrib,← mul_add,h,mul_one,hv.2]
  rw [pay,blend_dot]
  linarith

private theorem best_upper (P : Fin (H+1) → Set I) (c : Fin (H+1) → ℝ)
    {u : I → ℝ} (hu : u ∈ poly P c) {f : I → ℝ} {M : ℝ}
    (bound : ∀ i, f i ≤ M) (core : ∀ i ∈ P (Fin.last H), f i = 1/2) (hm : 1/2 ≤ M) :
    dot u f ≤ 1/2 + c (Fin.last H)*(M-1/2) := by
  let S := P (Fin.last H)
  calc
    dot u f ≤ ∑ i, u i * (1/2 + if i ∉ S then M-1/2 else 0) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hu.1.1 i)
      by_cases h : i ∈ S
      · simp [h,core i h]
      · simpa [h] using bound i
    _ = 1/2 + outside u S * (M-1/2) := by
      simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,← Finset.sum_filter,outside]
      rw [← Finset.sum_mul,← Finset.sum_mul,hu.1.2,one_mul]
    _ ≤ _ := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right (hu.2 (Fin.last H)) (sub_nonneg.mpr hm)) _

/-- Rows in the last core have common mean one half under the public opponent.
    The anchor and complementary public row force exactly one half against any
    column distribution.  An arbitrary maximizer of the row means can receive
    the full final-layer cap, even when intermediate constraints are present. -/
theorem exact {P : Fin (H+1) → Set I} {Q : Fin (H+1) → Set J} {c : Fin (H+1) → ℝ}
    (hm : Monotone P) {a b : I} (ha : a ∈ P 0) (hb : b ∈ P 0) (ne : a ≠ b)
    (hs0 : 0 ≤ c (Fin.last H)) (hs1 : c (Fin.last H) ≤ 1)
    (hs : ∀ k, c (Fin.last H) ≤ c k) {g : J → Bool} (X : I → J → Bool)
    {q : J → ℝ} (hq : q ∈ poly Q c) (balanced : dot q (fun j => if g j then 1 else 0) = 1/2)
    (i : I) (peak : ∀ r, dot q (board (P (Fin.last H)) b g X r) ≤
      dot q (board (P (Fin.last H)) b g X i)) :
    blend a b (1/2) ∈ poly P c ∧
      IsGreatest (gaps (board (P (Fin.last H)) b g X) P Q c (blend a b (1/2)) q)
        (c (Fin.last H) * (dot q (board (P (Fin.last H)) b g X i)-1/2)) := by
  let A := board (P (Fin.last H)) b g X
  let f (r : I) := dot q (A r)
  let s := c (Fin.last H)
  have ca := hm (Fin.zero_le (Fin.last H)) ha
  have cb := hm (Fin.zero_le (Fin.last H)) hb
  have core (r : I) (hr : r ∈ P (Fin.last H)) : f r = 1/2 := core_mean hr hq.1 balanced
  have cols (v : J → ℝ) (hv : v ∈ poly Q c) : pay A (blend a b (1/2)) v = 1/2 :=
    all_columns ca cb ne hv.1
  have fbound : 1/2 ≤ f i := (core a ca).symm.le.trans (peak a)
  refine ⟨half_local P hm ha hb (fun k => hs0.trans (hs k)),?_,?_⟩
  · refine ⟨blend a i s,blend_mem hm ha i hs0 hs1 hs,q,hq,?_⟩
    change dot (blend a i s) f - pay A (blend a b (1/2)) q = s * (f i-1/2)
    rw [cols q hq,blend_dot,core a ca]
    ring
  · rintro z ⟨u,hu,v,hv,rfl⟩
    change dot u f - pay A (blend a b (1/2)) v ≤ s * (f i-1/2)
    rw [cols v hv]
    linarith only [best_upper P c hu peak core fbound]

#print axioms binary
#print axioms exact
end
end Paper01.GapScalarBoard
