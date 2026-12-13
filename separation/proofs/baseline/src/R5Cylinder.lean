import V2Linear

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {I X : Type} [DecidableEq I] [Fintype I]

/-- Which base bits are read is a deterministic function of the answers. -/
def Cyl (T : (I → Bool) → X) (S : X → Finset I) :=
  ∀ A B, T A = T B ↔ ∀ c ∈ S (T A), A c = B c

theorem match_prob (f : I → Law Bool) (U : Finset I) (A : I → Bool) :
    (Law.joint f).E (fun B => flag (∀ c ∈ U, A c = B c)) = ∏ c ∈ U, (f c).wt (A c) := by
  let g := fun (c : I) (b : Bool) => if c ∈ U then flag (A c=b) else 1
  have h (B : I → Bool) : flag (∀ c ∈ U, A c = B c) = ∏ c, g c (B c) := by
    by_cases e : ∀ c ∈ U, A c = B c
    · rw [flag_yes e]
      symm
      apply prod_eq_one
      intro c _
      unfold g
      split
      · exact flag_yes (e c (by assumption))
      exact rfl
    rw [flag_no e]
    push Not at e
    obtain ⟨c,hc,k⟩ := e
    exact (prod_eq_zero (mem_univ c) (by simp [g,hc,k])).symm
  simp only [h]
  rw [Law.independent f g]
  apply Eq.trans (b:=∏ c, if c ∈ U then (f c).wt (A c) else 1)
  · apply prod_congr rfl
    intro c _
    by_cases hc : c ∈ U
    · simp [g,hc,flag,Law.E]
    simp [g,hc]
  rw [←prod_filter,filter_mem_eq_inter,univ_inter]

omit [DecidableEq I] in
theorem on_range {Y : Type} [Fintype Y] (T : Y → X) (P Q : Law Y)
    (Z : Y → ℝ) (same : ∀ a b, T a=T b → Z a=Z b)
    (step : ∀ a, Q.E (fun b => flag (T a=T b)) =
      P.E (fun b => flag (T a=T b))*Z a) (u : X → ℝ) :
    Q.E (fun b => u (T b)) = P.E (fun b => Z b * u (T b)) := by
  let F := univ.image T
  let f := fun (x : X) (b : Y) => flag (x=T b)*u (T b)
  have eq (b : Y) : ∑ x ∈ F, f x b = u (T b) := by
    have h : T b ∈ F := mem_image_of_mem T (mem_univ b)
    simp [f,flag,ite_mul,h]
  have lines (x) (hx : x∈F) : Q.E (f x) = P.E (fun b => Z b * f x b) := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have f1 (b) : f (T a) b = u (T a)*flag (T a=T b) := by
      by_cases e : T a=T b <;> simp [e,f]
    have f2 (b) : Z b * f (T a) b = Z a*u (T a)*flag (T a=T b) := by
      rw [f1]
      by_cases e : T a=T b
      · rw [same a b e,mul_assoc]
      simp [e]
    rw [funext f2,funext f1,Law.smul,Law.smul,step]
    ring
  have z := sum_congr (s₁:=F) rfl lines
  unfold Law.E at z
  rw [sum_comm,sum_comm (s:=F)] at z
  simp only [←mul_sum,eq] at z
  exact z

theorem Cyl.ratio {T : (I → Bool) → X} {S : X → Finset I} (cyl : Cyl T S)
    (f g : I → Law Bool) (l : I → Bool → ℝ) (e : ∀ c b, (g c).wt b=(f c).wt b*l c b)
    (u : X → ℝ) :
    (Law.joint g).E (fun A => u (T A)) =
      (Law.joint f).E (fun A => (∏ c ∈ S (T A), l c (A c)) * u (T A)) := by
  apply on_range
  · intro A B h
    conv_rhs => rw [←h]
    exact prod_congr rfl (fun c hc => congrArg (l c) ((cyl A B).mp h c hc))
  · intro A
    simp only [cyl A,match_prob,e,prod_mul_distrib]

theorem history_cyl (ask : RuleB n) (k : ℕ) : Cyl (history ask k) addresses := by
  intro A B
  refine ⟨?_,same ask k A B⟩
  induction k with
  | zero => simp [history,run,addresses]
  | succ k ih =>
    let x := history ask k A
    let y := history ask k B
    change extendH x (ask k x) A = extendH y (ask k y) B →
      ∀ c ∈ addresses (extendH x (ask k x) A), A c=B c
    rw [addrExtend]
    intro h c hc
    have ⟨ans,old⟩ := List.cons.inj h
    rcases mem_union.mp hc with e|e
    · exact ih old c e
    rw [←old] at ans
    have r := congrArg Prod.snd ((List.map_inj_left.mp ans) c (List.mem_toFinset.mp e))
    change bit A c=bit B c at r
    cases a:A c <;> cases b:B c <;> simp [bit,a,b] at r ⊢

#print axioms history_cyl
#print axioms Cyl.ratio
end
end RoundBudget

