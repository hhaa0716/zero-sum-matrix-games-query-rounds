import Edge2AdviceGadget
namespace Edge2.Advice
open Finset
noncomputable section
variable {N m r : ℕ} {a t : ℝ} {M : Mask r N} {B : Board m N}
def Feasible (M : Mask r N) (t : ℝ) (B : Board m N) :=
  ∃ y : Vec N, Dist y ∧ (∀ i, |pay y (B i)-1/2| ≤ t) ∧
    (∀ g, 2*t ≤ omitMass M g y)
def Limited (M : Mask r N) (a : ℝ) :=
  ∀ j, ∑ g, bit (M g j) ≤ 3*a*r

theorem halvesMass {y : Vec N} (hy : Dist y) (ht : 0 ≤ t) :
    mass (join (halves t y)) = 1/(1+2*t) := by
  have point (j) : join (halves t y) j = y j/(1+2*t) := by
    unfold join halves
    field_simp
    ring
  unfold mass
  simp only [point,← sum_div,hy.2]
theorem halvesPay {y : Vec N} (ht : 0 ≤ t) (x : Row N) :
    pay (join (halves t y)) x = pay y x/(1+2*t) := by
  unfold pay
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  simp only [join,halves]
  field_simp
  ring

variable [NeZero m] [NeZero N]
theorem lift (ht : 0 ≤ t) (h : Feasible M t B) :
    ∃ z : Cols N → ℝ, Dist z ∧ ∀ i, E z (val (gadget M) B i) ≤ 1/2 := by
  obtain ⟨y,hy,f,o⟩ := h
  refine ⟨halves t y,⟨?_,?_⟩,?_⟩
  · rintro (_|⟨b,j⟩)
    · simp only [halves];positivity
    · exact div_nonneg (hy.1 j) (by positivity)
  · rw [total,halvesMass hy ht]
    simp only [halves]
    field_simp
    ring
  · rintro (⟨i,b⟩|⟨b,g⟩)
    · rw [original,halvesMass hy ht,halvesPay ht]
      obtain ⟨l,r⟩ := abs_le.mp (f i)
      split <;> field_simp <;> linarith
    rw [guard]
    have p (j : Fin N) : part (halves t y) b j = y j/(2*(1+2*t)) := rfl
    have em : mass (part (halves t y) b) = 1/(2*(1+2*t)) := by
      simp only [mass,p,← sum_div,hy.2]
    have eo : omitMass M g (part (halves t y) b) = omitMass M g y/(2*(1+2*t)) := by
      unfold omitMass E
      rw [sum_div]
      exact sum_congr rfl fun j _ => by rw [p,div_mul_eq_mul_div]
    rw [em,eo]
    simp only [halves]
    field_simp
    linarith [o g]

omit [NeZero N] in
theorem omitBound (h : Limited M a) (z : Vec N) (hz : ∀ j, 0 ≤ z j) :
    ∑ g, omitMass M g z ≤ mass z * (3*a*r) := by
  unfold omitMass E mass
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h j) (hz j)

theorem back (ha : 0 < a) (ha' : a ≤ 1/48) (hr : 0 < r) (lim : Limited M a)
    {z : Cols N → ℝ} (hz : Dist z)
    (fit : ∀ i, E z (val (gadget M) B i) ≤ 1/2+a/8) :
    Dist (nz z) ∧ ∀ i, Fit a (nz z) (B i) := by
  have eq : mass (part z true) + mass (part z false) = 1-z none := by
    have sum := total z
    rw [hz.2] at sum
    simp only [mass,part,join,sum_add_distrib] at sum ⊢
    linarith
  have bound (b : Bool) : z none+mass (part z b) - mass (part z b)*(3*a) ≤ 1/2+a/8 := by
    have e (g : Fin r) := fit (.inr (b,g))
    simp only [guard] at e
    have u := sum_le_sum (s:=univ) (fun i _ => e i)
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at u
    have v := omitBound lim (part z b) (fun j => hz.1 _)
    apply (mul_le_mul_iff_right₀ (show 0 < (r:ℝ) by positivity)).mp
    linarith only [v,u]
  have small : z none ≤ 13*a/4 := by
    nlinarith only [eq,bound true,bound false,mul_nonneg ha.le (hz.1 none),
      congrArg (fun x => x*a) eq]
  have dz : z none < 1 := by linarith
  have good : 1/2+a/8 ≤ (1-z none)*(1/2+2*a) := by
    nlinarith [mul_le_mul_of_nonneg_right small ha.le]
  refine ⟨nzDist hz dz,fun i => ?_⟩
  have lo := fit (.inl (i,false))
  have hi := fit (.inl (i,true))
  simp only [original,Bool.false_eq_true,if_false,if_true,nzPay dz] at lo hi
  have mass0 : mass (join z) = 1-z none := by linarith [total z,hz.2]
  have l : 1/2-2*a ≤ pay (nz z) (B i) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr dz)).mp
    linarith
  have u : pay (nz z) (B i) ≤ 1/2+2*a :=
    (mul_le_mul_iff_right₀ (sub_pos.mpr dz)).mp (hi.trans good)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms lift
#print axioms back
end
end Edge2.Advice