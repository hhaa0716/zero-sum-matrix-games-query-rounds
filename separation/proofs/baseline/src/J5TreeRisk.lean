import J5Tree
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


variable [NeZero n]
variable {u : Team n} {x : Page n K}

theorem one (h : Actor n T K) (hJ : 0<J) (ht : t<T)
    (go : live N x) (ok : Valid (2*N) x.I)
    (w : World n J T K → ℝ) (hw : ∀ a,0 ≤ w a) :
    ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ fee n T K (2*N)) ∧
      E w (fun a => debt N (t+1) u a (playOne x P ht a)) ≤
      E w (fun a => debt N t u a x+stageRisk n K) := by
  let v (a : Grid n J) := ∑ d : Script n T K, if Sound N t u (a,d) x then w (a,d) else 0
  have hv (a) : 0 ≤ v a := sum_nonneg fun _ _ => ite_nonneg (hw _) le_rfl
  obtain ⟨P,cap,bound⟩ := h hJ ht x.I ok v hv
  refine ⟨P,cap,?_⟩
  let f (a : Grid n J) := if Cert T t x.I a (P.out a) then loss (P.out a).W else 1
  let c := loss x.I.W+stageRisk n K
  have b1 : E w (fun a => if Sound N t u a x then f a.1-c else 0) ≤ 0 := by
    have e : E w (fun a => if Sound N t u a x then f a.1-c else 0) =
        E v (fun a => f a-c) := by
      unfold E
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      unfold v
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      by_cases r : Sound N t u (a,d) x <;> simp [r]
    rw [e,E_sub]
    change E v f - (∑ a,v a*c) ≤ 0
    rw [←sum_mul]
    exact sub_nonpos.mpr bound
  rw [←sub_nonpos,← E_sub]
  apply le_trans _ b1
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  dsimp only
  split
  next g =>
    have d : debt N t u a x = loss x.I.W := if_pos g
    rw [d]
    exact sub_le_sub (debt_step g go ht P) le_rfl
  next g =>
    have d : debt N t u a x = 1 := if_neg g
    rw [d,sub_nonpos]
    exact debt_le.trans (le_add_of_nonneg_right (by unfold stageRisk; positivity))

theorem run (h : Actor n T K) (hJ : 0<J) (remain : t+b=T)
    (x : Page n K) (w : World n J T K → ℝ) (hw : ∀ a,0 ≤ w a) :
    ∃ F, Tree N t b x F ∧ E w (fun a => debt N T u a (F a)) ≤
        E w (fun a => debt N t u a x+b*stageRisk n K) := by
  induction b generalizing t x w with
  | zero =>
    refine ⟨_,.halt (Or.inl rfl),?_⟩
    simp [show t=T by omega]
  | succ b ih =>
    by_cases active : live N x ∧ Valid (2*N) x.I
    · have ht : t<T := by omega
      obtain ⟨P,cap,risk⟩ := one (u:=u) h hJ ht active.1 active.2 w hw
      let Y := playOne x P ht
      let v (z : Page n K) (a : World n J T K) := if Y a = z then w a else 0
      choose F tree e using fun z => ih (t:=t+1) (by omega) z (v z)
        (fun a => ite_nonneg (hw a) le_rfl)
      refine ⟨_,.node ht active.1 P cap F tree,?_⟩
      let W := univ.image Y
      have mem a : Y a ∈ W := mem_image_of_mem _ (mem_univ _)
      have l := sum_le_sum (s:=W) (fun z _ => e z)
      unfold E at l
      conv_rhs at l => rw [sum_comm]
      conv_lhs at l => rw [sum_comm]
      simp only [v,ite_mul,zero_mul,sum_ite_eq,mem,if_true] at l
      apply le_trans l
      change E w (fun a => debt N (t+1) u a (Y a)+b*stageRisk n K) ≤ _
      rw [E_add]
      apply (add_le_add risk le_rfl).trans
      rw [← E_add]
      exact le_of_eq (congrArg (E w) (funext fun a => by push_cast;ring))
    · have neg := not_and_or.mp active
      refine ⟨_,.halt (Or.inr neg),?_⟩
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw a)
      apply le_add_of_le_of_nonneg _ (by unfold stageRisk;positivity)
      by_cases g : Sound N t u a x
      · have dead : ¬live N x := fun go =>
          active ⟨go,g.1.valid.1,g.1.valid.2.1,fits go.2⟩
        have full : Sound N T u a x := ⟨g.1,g.2.1.trans (by omega),fun go => (dead go).elim⟩
        simp only [debt,full,g,if_true,le_refl]
      · rw [show debt N t u a x = 1 from if_neg g]; exact debt_le

#print axioms one
#print axioms run
end
end Review.Engine.Paired