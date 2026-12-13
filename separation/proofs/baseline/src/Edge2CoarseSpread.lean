import Edge2CoarseSmoothLaw
namespace Edge2.Coarse
open Finset
open Real (exp)
noncomputable section
variable {m n d : ℕ} {s : Rates} {π : ℝ}
def ones (S : Finset (Fin n)) (x : Row n) := flag (∀ j ∈ S, x j = true)
theorem probOnes (S : Finset (Fin n)) (p : ℝ) :
    E (bits (fun _ => p)) (ones S) = p ^ S.card := by
  let g (j : Fin n) (b : Bool) := if j ∈ S then bit b else (1:ℝ)
  have e : ones S = product g := by
    funext x
    unfold ones product g
    by_cases h : ∀ j ∈ S, x j = true
    · rw [flag_yes h]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ S
      · simp [hi,h i hi,bit]
      simp [hi]
    rw [flag_no h]
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    exact (prod_eq_zero (mem_univ j) (by simp [bit,hj,hj'])).symm
  rw [e,bits,productE]
  have h (i : Fin n) : E (atom p) (g i) = if i ∈ S then p else 1 := by
    by_cases hi : i ∈ S <;> simp [E,g,atom,bit,hi]
  simp only [h]
  rw [← prod_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,prod_const]
theorem rowMiss (hs : OK s) (hπ : Strict π) (S : Finset (Fin n)) (hd : S.card ≤ d) :
    E (law s (prior π)) (fun x => 1-ones S x) ≤ exp (-(s.p^d)) := by
  have eq (p : ℝ) : full p (prior (n:=n) π) = fun _ => p := by funext;simp [full,prior]
  have hD := lawDist (n:=n) (a:=prior π) hπ hs
  rw [E_sub,hD.const,lawE,eq,eq,probOnes,probOnes]
  have e := pow_le_pow_of_le_one hs.hp.1.le hs.hp.2.le hd
  have f := pow_le_pow_left₀ hs.hp.1.le hs.pq S.card
  change 1 - ((1-π)*s.p^S.card + π*s.q^S.card) ≤ _
  apply le_trans _ (Real.add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left f hπ.1.le]
def missing (f : Fin d → Fin n) (B : Board m n) :=
  product (fun _ x => 1-ones (univ.image f) x) B
def covers (d : ℕ) (B : Board m n) :=
  ∀ f : Fin d → Fin n, ∃ i, ∀ j ∈ univ.image f, B i j = true
def coverError (m n d : ℕ) (s : Rates) := (n:ℝ)^d * exp (-(m:ℝ)*s.p^d)
theorem coverBound (hs : OK s) (hπ : Strict π) (m n d : ℕ) :
    E (priorLaw m n s π) (fun B => flag (¬covers d B)) ≤ coverError m n d s := by
  have hd : Dist (priorLaw m n s π) := productDist (fun _ => lawDist (a:=prior π) hπ hs)
  have le (B : Board m n) : flag (¬covers d B) ≤ ∑ f : Fin d → Fin n, missing f B := by
    have pos (f : Fin d → Fin n) (_ : f ∈ univ) : 0 ≤ missing f B := by
      unfold missing product ones
      exact prod_nonneg fun _ _ => sub_nonneg.mpr (flag_le _)
    by_cases h : covers d B
    · rw [flag_no (not_not.mpr h)]; exact sum_nonneg pos
    rw [flag_yes h]
    unfold covers at h
    obtain ⟨f,hf⟩ := not_forall.mp h
    apply le_trans _ (single_le_sum pos (mem_univ f))
    unfold missing product ones
    apply le_of_eq
    symm
    apply prod_eq_one
    intro i _
    ·
      change 1 - flag (∀ j ∈ univ.image f, B i j = true) = (1:ℝ)
      rw [flag_no (not_exists.mp hf i),sub_zero]
  have e := hd.mono le
  rw [E_sum _ univ missing] at e
  have pt (f : Fin d → Fin n) : E (priorLaw m n s π) (missing f) ≤ exp (-(m:ℝ)*s.p^d) := by
    have card : (univ.image f).card ≤ d := card_image_le.trans (by simp)
    unfold priorLaw density missing
    rw [productE,prod_const,card_univ,Fintype.card_fin]
    have pos := (lawDist (a:=prior π) hπ hs (n:=n)).nn
      (fun x => sub_nonneg.mpr (show ones (univ.image f) x ≤ 1 from flag_le _))
    apply (pow_le_pow_left₀ pos (rowMiss hs hπ _ card) m).trans_eq
    rw [← Real.exp_nat_mul,neg_mul,mul_neg]
  apply e.trans
  apply (sum_le_sum (fun f _ => pt f)).trans_eq
  simp [coverError]
theorem coverSpread (hs : OK s) {B : Board m n} (h : covers d B)
    {y : Vec n} (dy : Dist y) (fit : ∀ i, pay y (B i) ≤ threshold s) : Spread d y := by
  refine ⟨dy.2,?_⟩
  intro S hS
  rcases eq_empty_or_nonempty S with rfl | hn
  · norm_num
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin d) by simpa using hS)
  let f := fun i => (Function.invFun e i).val
  obtain ⟨i,hi⟩ := h f
  have le : (∑ j ∈ S, y j) ≤ pay y (B i) := by
    calc
      _ = ∑ j ∈ S, y j * bit (B i j) := by
        apply sum_congr rfl
        intro j hj
        have mem : j ∈ univ.image f := mem_image.mpr
          ⟨e ⟨j,hj⟩,mem_univ _,by unfold f;rw [Function.leftInverse_invFun e.injective]⟩
        simp [hi j mem,bit]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (dy.1 j) (by cases B i j <;> simp [bit]))
  exact le.trans_lt ((fit i).trans_lt (hs.small.trans (by linarith [hs.hq.2])))
#print axioms coverBound
#print axioms coverSpread
end
end Edge2.Coarse