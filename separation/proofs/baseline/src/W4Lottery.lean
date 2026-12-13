import Batch2Posterior

/-! Derandomized candidate lists. At each list head the decision is
made on an entire level set of the acceptance probability. The suffix
is reweighted by the common rejection probability on that level set. -/
namespace Thin
open Batch2 Finset
open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [Nonempty C]

theorem chooseLevel (r A B : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ f : ℝ → Bool, (∑ i, if f (r i) then A i else B i) ≤
      ∑ i, (r i*A i+(1-r i)*B i) := by
  let S := fun x => univ.filter (fun i => r i = x)
  let f (x : ℝ) := decide ((∑ i ∈ S x, A i) ≤ ∑ i ∈ S x, B i)
  refine ⟨f,?_⟩
  have img (i) (hi : i ∈ univ) : r i ∈ univ.image r := mem_image_of_mem r hi
  rw [← sum_fiberwise_of_maps_to img,← sum_fiberwise_of_maps_to img
    (fun i => r i*A i+(1-r i)*B i)]
  apply sum_le_sum
  intro x hx
  have hb : 0 ≤ x ∧ x ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hr i
  let F (t : ℝ) (i : I) := if f t then A i else B i
  let G (t : ℝ) (i : I) := t*A i + (1-t)*B i
  have l : (∑ i ∈ S x, F (r i) i) = ∑ i ∈ S x, F x i :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have u : (∑ i ∈ S x, G (r i) i) = ∑ i ∈ S x, G x i :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  change (∑ i ∈ S x, F (r i) i) ≤ ∑ i ∈ S x, G (r i) i
  rw [l,u]
  unfold G F
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  by_cases h : (∑ i ∈ S x, A i) ≤ ∑ i ∈ S x, B i
  · simp only [f,decide_eq_true_eq,if_pos h]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb.2)]
  simp only [f,decide_eq_true_eq,if_neg h]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb.1]

omit [Nonempty C] in
theorem oneCell {p : C → ℝ} (hp : Prob p) (F : C → ℝ) {v : ℝ}
    (h : ∑ c, p c*F c ≤ v) : ∃ c, F c ≤ v := by
  by_contra! e
  have pos : ∃ c, 0 < p c := by
    by_contra! no
    have z := sum_nonpos (s:=univ) (fun i _ => no i)
    linarith [hp.2]
  obtain ⟨c,hc⟩ := pos
  have less : ∑ a, p a*v < ∑ a, p a*F a :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (e i).le (hp.1 i))
      ⟨c,mem_univ _,mul_lt_mul_of_pos_left (e c) hc⟩
  rw [← sum_mul,hp.2,one_mul] at less
  linarith

theorem lottery (K : ℕ) (p : C → ℝ) (r g : I → C → ℝ) (w : I → ℝ) {δ : ℝ}
    (hp : Prob p) (hr : ∀ i c, 0 ≤ r i c ∧ r i c ≤ 1)
    (hg : ∀ i c, g i c ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (_hδ : 0<δ) (hδ' : δ≤1)
    (zero : ∀ i, ∑ c, p c * r i c * g i c ≤ 0)
    (mass : ∀ i, δ ≤ ∑ c, p c * r i c) :
    ∃ (L : Finset C) (f : I → C), L.card ≤ K+1 ∧
      (∀ i, f i ∈ L) ∧
      (∀ i j, (∀ c ∈ L, r i c = r j c) → f i=f j) ∧
      ∑ i, w i*g i (f i) ≤ (1-δ)^K * ∑ i, w i := by
  induction K generalizing w with
  | zero =>
    let c := Classical.arbitrary C
    refine ⟨{c},fun _ => c,by simp,fun _ => mem_singleton_self _,fun _ _ _ => rfl,?_⟩
    rw [pow_zero,one_mul]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hg i c)
  | succ k ih =>
    let q := (1-δ)^k
    let F (c : C) := ∑ i, (w i*r i c*g i c + q*(w i*(1-r i c)))
    have hi (i : I) :
        ∑ c, p c*(w i*r i c*g i c+q*(w i*(1-r i c))) ≤ (1-δ)^(k+1)*w i := by
      calc
        _ = w i * (∑ c, p c*r i c*g i c) + q*w i*((∑ c, p c)-∑ c,p c*r i c) := by
          rw [mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := by
          rw [hp.2,pow_succ]
          have qq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hδ') _
          have z := mul_le_mul_of_nonneg_left (zero i) (hw i)
          have e := mul_le_mul_of_nonneg_left (mass i) (mul_nonneg qq (hw i))
          unfold q at e
          linarith
    have hF : ∑ c, p c*F c ≤ (1-δ)^(k+1)*∑ i, w i := by
      unfold F
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum (fun i _ => hi i)
    obtain ⟨c,cheap⟩ := oneCell hp F hF
    obtain ⟨L,f,len,mem,visible,le⟩ := ih (fun i => w i*(1-r i c))
      (fun i => mul_nonneg (hw i) (sub_nonneg.mpr (hr i c).2))
    obtain ⟨b,step⟩ := chooseLevel (fun i => r i c) (fun i => w i*g i c)
      (fun i => w i*g i (f i)) (fun i => hr i c)
    let h (i : I) := if b (r i c) then c else f i
    refine ⟨insert c L,h,(card_insert_le ..).trans (Nat.add_le_add_right len 1),?_,?_,?_⟩
    · intro i
      unfold h
      split
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem i)
    · intro i j e
      unfold h
      rw [e c (mem_insert_self ..),visible i j (fun l hl => e l (mem_insert_of_mem hl))]
    · apply le_trans _ cheap
      have eq : ∑ i,w i*g i (h i) = ∑ i, if b (r i c) then w i*g i c else w i*g i (f i) :=
        sum_congr rfl fun i _ => by unfold h;split <;> rfl
      rw [eq]
      apply step.trans
      unfold F
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      apply add_le_add
      · exact le_of_eq (sum_congr rfl (fun _ _ => by ring))
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => by ring)) le

#print axioms chooseLevel
#print axioms lottery
end
end Thin