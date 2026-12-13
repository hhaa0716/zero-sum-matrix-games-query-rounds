import M5Thin

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}


structure Face (n J : ℕ) where
  A : Grid n J → Pay n
  addr : Cell n → Cell n
  unit : ∀ a i j, A a i j ∈ Set.Icc (0:ℝ) 1
  localPay : ∀ a b i j, board a (addr (i,j)) = board b (addr (i,j)) → A a i j = A b i j

def jobs (F : Face n J) (S : SetN n) (u : Fin m → Fin n) :=
  (S ×ˢ univ.image u).image F.addr

def round (F : Face n J) (S : SetN n) (hm : 0<m) (u : Fin m → Fin n) (z : ℝ) :
    Plan n J 1 (Vec n × SetN n) :=
  Plan.one (jobs F S u) (fun a => (avg hm u, leftOver S (avg hm u) (F.A a) z)) (by
    intro a b h
    refine Prod.ext rfl ?_
    change leftOver S (avg hm u) (F.A a) z = leftOver S (avg hm u) (F.A b) z
    ext i
    simp only [leftOver,mem_filter,eval_avg,emp_eq]
    by_cases hi : i ∈ S
    · have e (j : Fin m) : F.A a i (u j) = F.A b i (u j) :=
        F.localPay _ _ _ _ (h _ (mem_image_of_mem _
          (mem_product.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩)))
      simp only [e]
    · simp [hi])

def Safe (F : Face n J) (S : SetN n) (p : Vec n) (z : ℝ) (a : Grid n J) :=
  ∀ i ∈ S, mean p (F.A a i) ≤ z

theorem probe (F : Face n J) (S : SetN n) (p : Vec n) (z : ℝ) (hm : 0<m)
    (hd : 0 < d) (hδ : 0 < δ) (cost : S.card*(m:ℝ) ≤ q)
    (risk : (n:ℝ)^(0.8:ℝ) + n*exp (-(m*δ^2)) ≤ e*d) :
    Can 1 q e (fun a (x : Vec n × SetN n) =>
      ((leftOver univ p (F.A a) z).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ) →
      (x.2.card:ℝ) ≤ d ∧ ∀ i ∈ S, i ∉ x.2 → mean x.1 (F.A a i) ≤ z+δ) := by
  apply Can.random _ (iid_prob p.property m) (fun u => round F S hm u (z+δ))
  intro a
  let P := tuple m p.val
  have hp : Prob P := iid_prob p.property m
  by_cases ok : ((leftOver univ p (F.A a) z).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ)
  · apply le_of_mul_le_mul_right _ hd
    rw [mul_comm _ d, ← E_mul]
    apply le_trans _ ((small hm hδ S p (F.A a) (F.unit a) z).trans
      ((add_le_add_left ok _).trans risk))
    apply E_mono hp
    intro u
    unfold Plan.bad
    split
    · simp
    · rename_i he
      rw [mul_one]
      by_contra! lt
      apply he
      constructor
      · have b : (jobs F S u).card ≤ S.card*m :=
          card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul_left _ (by
            simpa using (card_image_le (s:=univ) (f:=u))))
        change (((∑ _ ∈ range 1, (jobs F S u).card):ℕ):ℝ) ≤ q
        simp only [sum_range_one]
        exact (Nat.cast_le.mpr b).trans (by push_cast;exact cost)
      · intro _
        exact ⟨lt.le,fun i hi ne => le_of_not_gt (fun h =>
          ne (mem_filter.mpr ⟨hi,h⟩))⟩
  · have nn : 0 ≤ e := nonneg_of_mul_nonneg_left
      (le_trans (by positivity) risk) hd
    apply le_trans _ ((E_const hp 0).le.trans nn)
    apply E_mono hp
    intro u
    unfold Plan.bad
    split
    · exact le_rfl
    · rename_i he
      apply False.elim
      apply he
      have b : (jobs F S u).card ≤ S.card*m :=
        card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul_left _ (by
          simpa using (card_image_le (s:=univ) (f:=u))))
      refine ⟨?_,fun f => False.elim (ok f)⟩
      change (((∑ _ ∈ range 1, (jobs F S u).card):ℕ):ℝ) ≤ q
      simp only [sum_range_one]
      exact (Nat.cast_le.mpr b).trans (by push_cast;exact cost)

#print axioms probe
end
end Review.Stair
