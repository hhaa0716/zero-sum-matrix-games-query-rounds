import Batch2Increment

namespace Batch2.Lower
open Finset Real Online
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {T d : ℕ} {h : ℝ}
variable {z : Fin T → Online.Stream I T → I → ℝ}

structure Rule (z : Fin T → Online.Stream I T → I → ℝ) : Prop where
  valid : ∀ t x, Prob (z t x)
  past : ∀ t x y, (∀ j : Fin T, j < t → x j = y j) → z t x = z t y

def level (h : ℝ) := 1/2+h/4

theorem build (hz : Rule z) (hd : d ≤ T) (hh : 0 ≤ h) (h1 : h ≤ 1)
    (small : ∀ t : ℕ, t ≤ d → ((d:ℝ)+2)*(exp (t*h^2)/Fintype.card I) ≤ 1/4)
    (b : ℕ) (hb : b ≤ d) :
    ∃ (p : I → ℝ) (V : Online.Stream I T), Prob p ∧
    power p ≤ exp (b*h^2)/Fintype.card I ∧ (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ t : Fin T, t.val < b → E (z t V) (V t) ≤ 1/2 ∧ level h ≤ E p (V t)) ∧
    (∀ t : Fin T, b ≤ t.val → V t = fun _ => level h) := by
  induction b with
  | zero =>
    have pos : 0 < (Fintype.card I:ℝ) := by positivity
    refine ⟨fun _ => 1/(Fintype.card I:ℝ),fun _ _ => level h,?_,?_,?_,by simp,fun _ _ => rfl⟩
    · refine ⟨fun _ => by positivity,?_⟩
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self pos.ne']
    · simp only [power,sum_const,card_univ,nsmul_eq_mul,Nat.cast_zero,zero_mul,exp_zero]
      apply le_of_eq;field_simp
    · intro t i; unfold level;constructor <;> linarith
  | succ b ih =>
    obtain ⟨p,V,hp,e,u,prev,tail⟩ := ih (by omega)
    let t : Fin T := ⟨b,by omega⟩
    let data := fun j : Fin d => V (Fin.castLE hd j)
    have low := (mul_le_mul_of_nonneg_left e (show 0 ≤ (d:ℝ)+2 by positivity)).trans
      (small b (by omega))
    obtain ⟨q,y,hq,uy,le,ge,keep,pot⟩ := increment hp (z t V) data hh h1 low
    let W := Function.update V t y
    have old (j : Fin T) (hj : j.val < b) : W j = V j :=
      Function.update_of_ne (show j ≠ t from ne_of_lt (show j < t from hj)) _ _
    have fixed (j : Fin T) (hj : j.val ≤ b) : z j W = z j V :=
      hz.past j W V (fun k hk => old k (lt_of_lt_of_le hk hj))
    refine ⟨q,W,hq,?_,?_,?_,?_⟩
    · apply pot.trans
      apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+h^2)).trans
      rw [← mul_div_assoc,Nat.cast_succ,add_mul (b:ℝ) 1,one_mul,Real.exp_add,mul_comm (exp _)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (h^2)]) (exp_pos _).le)
        (by positivity)
    · intro j i
      by_cases eq : j=t
      · simpa only [W,eq,Function.update_self] using uy i
      · simpa only [W,Function.update_of_ne eq] using u j i
    · intro j hj
      by_cases e : j.val=b
      · have eq : j=t := Fin.ext e
        subst j
        rw [fixed t le_rfl,show W t = y from Function.update_self _ _ _]
        exact ⟨le (hz.valid _ _),ge⟩
      · have e' : j.val < b := by omega
        have keep' : E q (V j) = E p (V j) := keep ⟨j.val,by omega⟩
        rw [fixed j e'.le,old j e',keep']
        exact prev j e'
    · intro j hj
      have ne : j ≠ t := ne_of_gt (show t < j from hj)
      exact (Function.update_of_ne ne y V).trans (tail j (by omega))

theorem gap_prefix [NeZero T] (hz : Rule z) (hd : d ≤ T) (hh : 0 ≤ h) (h1 : h ≤ 1)
    (small : ∀ t : ℕ, t ≤ d → ((d:ℝ)+2)*(exp (t*h^2)/Fintype.card I) ≤ 1/4) :
    ∃ V : Online.Stream I T, (∀ t i, V t i ∈ Set.Icc (0:ℝ) 1) ∧
      (d:ℝ)*(h/4) ≤ T*(restricted V).w - ∑ t, E (z t V) (V t) := by
  obtain ⟨p,V,hp,_,u,steps,tail⟩ := build hz hd hh h1 small d le_rfl
  obtain ⟨t,e⟩ := (restricted V).opt hp
  have high : level h ≤ (restricted V).w := by
    apply le_trans _ e
    rcases lt_or_ge t.val d with l|l
    · exact (steps t l).2
    · rw [tail t l,E_const hp]
  let f := fun j => (restricted V).w - E (z j V) (V j)
  have nn (j : Fin T) : 0 ≤ f j := by
    unfold f
    rcases lt_or_ge j.val d with l|l
    · unfold level at high;linarith [(steps j l).1]
    · rw [tail j l,E_const (hz.valid _ _)];linarith
  let a := Fin.castLE hd
  have inj : Function.Injective a := fun i j h => Fin.ext (congrArg (@Fin.val T) h)
  refine ⟨V,u,?_⟩
  calc
    _ = ∑ _ : Fin d, h/4 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ∑ j ∈ univ.image a, f j := by
      rw [sum_image inj.injOn]
      apply sum_le_sum
      intro j _
      unfold f
      unfold level at high
      linarith [(steps (a j) j.isLt).1]
    _ ≤ ∑ j, f j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)
    _ = _ := by simp [f,sum_sub_distrib]

#print axioms build
#print axioms gap_prefix
end
end Batch2.Lower

