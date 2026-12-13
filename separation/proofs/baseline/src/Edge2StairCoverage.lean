import Edge2CoarseSpread

namespace Edge2.Coarse.Stair
open Finset
open Real (exp)
noncomputable section
variable {n m D : ℕ} {r : Rates} {p : ℝ}
def common (B : Board m n) (S : Finset (Fin n)) := ∑ i, ones S (B i)
def thick (r : Rates) (D : ℕ) (B : Board m n) :=
  ∀ S : Finset (Fin n), S.card ≤ D → m*r.p^S.card/4 ≤ common B S
def light (r : Rates) (D : ℕ) (f : Fin D → Fin n) (B : Board m n) :=
  let S := univ.image f
  flag (common B S < m*r.p^S.card/4)
def error (m n D : ℕ) (r : Rates) := (n:ℝ)^D * exp (-(m:ℝ)*r.p^D/4)

theorem miss (hr : OK r) (hp : Strict p) (S : Finset (Fin n)) :
    E (law r (prior p)) (fun x => exp (-(ones S x))) ≤ exp (-(r.p^S.card)/2) := by
  have pos := lawDist (n:=n) (a:=prior p) hp hr
  have le (x : Row n) : exp (-(ones S x)) ≤ 1-ones S x/2 := by
    unfold ones flag
    split
    · rw [Real.exp_neg,← one_div]
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 1]
    simp
  have lo : r.p^S.card ≤ E (law r (prior p)) (ones S) := by
    have eq (a : ℝ) : full a (prior (n:=n) p) = fun _ => a := by funext;simp [full,prior]
    rw [lawE,eq,eq,probOnes,probOnes]
    have hi := pow_le_pow_left₀ hr.hp.1.le hr.pq S.card
    change _ ≤ (1-p)*r.p^S.card+p*r.q^S.card
    linarith [mul_le_mul_of_nonneg_left hi hp.1.le]
  have e := pos.mono le
  have id (x : Row n) : ones S x/2=(1/2)*ones S x := by ring
  simp only [id] at e
  rw [E_sub,pos.const,E_scale] at e
  linarith [Real.add_one_le_exp (-(r.p^S.card)/2)]

theorem missSet (hr : OK r) (hp : Strict p) (f : Fin D → Fin n) (m : ℕ) :
    E (priorLaw m n r p) (light r D f) ≤ exp (-(m:ℝ)*r.p^D/4) := by
  let S := univ.image f
  let g (x : Row n) := exp (-(ones S x))
  let c := m*r.p^S.card/4
  have hP : Dist (priorLaw m n r p) := productDist (fun _ => lawDist (a:=prior p) hp hr)
  have le (B : Board m n) : light r D f B ≤ exp c * product (fun _ => g) B := by
    change flag (common B S < c) ≤ _
    unfold product g
    rw [← Real.exp_sum,sum_neg_distrib,← Real.exp_add]
    by_cases e : common B S < c
    · rw [flag_yes e,Real.one_le_exp_iff]
      unfold common at e
      linarith
    rw [flag_no e]
    positivity
  have e := hP.mono le
  rw [E_scale,priorLaw,density,productE,prod_const,card_univ,Fintype.card_fin] at e
  have nn := (lawDist (a:=prior p) hp hr).nn (fun x => (show 0 ≤ g x from (Real.exp_pos _).le))
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn (miss hr hp S) m)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hD : S.card ≤ D := card_image_le.trans (by simp)
  have ep := pow_le_pow_of_le_one hr.hp.1.le hr.hp.2.le hD
  unfold c
  linarith only [mul_le_mul_of_nonneg_left ep (Nat.cast_nonneg (α:=ℝ) m)]

theorem coverage (hr : OK r) (hp : Strict p) (m n D : ℕ) :
    E (priorLaw m n r p) (fun B => flag (¬thick r D B)) ≤ error m n D r := by
  have hP : Dist (priorLaw m n r p) := productDist (fun _ => lawDist (a:=prior p) hp hr)
  have le (B : Board m n) :
      flag (¬thick r D B) ≤ ∑ f : Fin D → Fin n, light r D f B := by
    have pos (f : Fin D → Fin n) (_ : f ∈ univ) : 0 ≤ light r D f B := flag_nn _
    by_cases h : thick r D B
    · rw [flag_no (not_not.mpr h)]; exact sum_nonneg pos
    rw [flag_yes h]
    unfold thick at h
    push Not at h
    obtain ⟨S,hs,bad⟩ := h
    rcases eq_empty_or_nonempty S with rfl | hn
    · have e (x : Row n) : ones ∅ x = 1 := flag_yes (by simp)
      simp only [common,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,card_empty,pow_zero] at bad
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin D) by simpa using hs)
    let f := fun i => (Function.invFun e i).val
    have eq : univ.image f = S := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact (Function.invFun e i).property
      intro hj
      exact mem_image.mpr ⟨e ⟨j,hj⟩,mem_univ _,by unfold f;rw [Function.leftInverse_invFun e.injective]⟩
    apply le_trans _ (single_le_sum pos (mem_univ f))
    simp only [light,eq,flag_yes bad,le_refl]
  have e := hP.mono le
  rw [E_sum _ univ (light r D)] at e
  apply (e.trans (sum_le_sum (fun f _ => missSet hr hp f m))).trans_eq
  simp [error]
#print axioms coverage
end
end Edge2.Coarse.Stair