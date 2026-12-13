import J5Slice

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

abbrev Sample' (M m t : ℕ) := Fin M → Slice m t
def balanced (A : Sample' M m t) :=
  ∃ p : Fin M → ℝ, Edge2.Dist p ∧ ∀ i, (∑ k, p k * z (A k) i) = (t:ℝ)/m

def centered (A : Slice m t) (i : Fin m) := z A i - (t:ℝ)/m

theorem mix (A : Sample' M m t)
    (h : 0 ∈ Edge2.weights (fun k => centered (A k)) '' stdSimplex ℝ (Fin M)) :
    balanced A := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨p,hp,fun i => ?_⟩
  have eq := congrFun e i
  change (∑ k, p k • centered (A k)) i = 0 at eq
  rw [Finset.sum_apply] at eq
  simp only [Pi.smul_apply,smul_eq_mul,centered,mul_sub,sum_sub_distrib,←sum_mul,
    hp.2,one_mul] at eq
  exact sub_eq_zero.mp eq

theorem separate (A : Sample' M m t) (h : ¬ balanced A) :
    ∃ L : Vec m →ₗ[ℝ] ℝ, ∀ k, 0 < L (centered (A k)) := by
  let B := Edge2.weights (fun k => centered (A k))
  have out : 0 ∉ B '' stdSimplex ℝ (Fin M) := fun e => h (mix A e)
  have cc := (convex_stdSimplex ℝ (Fin M)).linear_image B
  have hc := ((isCompact_stdSimplex ℝ (Fin M)).image B.continuous_of_finiteDimensional).isClosed
  obtain ⟨L,a,lo,sep⟩ := geometric_hahn_banach_point_closed cc hc out
  rw [map_zero] at lo
  refine ⟨L.toLinearMap,fun j => lo.trans (sep _ ?_)⟩
  let y (i : Fin M) : ℝ := if i=j then 1 else 0
  have mem : y ∈ stdSimplex ℝ (Fin M) := by
    refine ⟨fun i => ?_,?_⟩
    · unfold y;split <;> norm_num
    · simp [y]
  refine ⟨y,mem,?_⟩
  change (∑ i, y i • centered (A i)) = _
  simp [y,ite_smul]

theorem orient (A : Sample' M m t) (h : ¬ balanced A) (hm : 0 < m) :
    ∃ w : Vec m, (∑ i, w i) = 0 ∧ ∀ k, X w (A k) < 0 := by
  obtain ⟨L,pos⟩ := separate A h
  let e (i : Fin m) : Vec m := fun j => if i=j then 1 else 0
  let g (i : Fin m) := L (e i)
  let a := (∑ i, g i) / m
  refine ⟨fun i => a-g i,?_,fun k => ?_⟩
  · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  · have eq : centered (A k) = ∑ i, centered (A k) i • e i := by
      funext j;rw [Finset.sum_apply];simp [e]
    have b := pos k
    rw [eq,map_sum] at b
    simp only [map_smul,smul_eq_mul,centered,sub_mul,sum_sub_distrib,←mul_sum] at b
    unfold X
    simp only [sub_mul,sum_sub_distrib,←mul_sum,zsum]
    have ac : a * t = (t:ℝ)/m * ∑ i, L (e i) := by unfold a g;ring
    rw [ac]
    simp only [g, mul_comm (L _)]
    linarith

theorem vector (A : Sample' M m t) (hm : 0 < m) (hM : 0 < M) (h : ¬ balanced A) :
    ∃ w : Vec m, Unit w ∧ ∀ k, X w (A k) < 0 := by
  obtain ⟨w,c,b⟩ := orient A h hm
  let a := ∑ i, w i ^ 2
  have pa : 0 < a := by
    have non (i : Fin m) (_ : i ∈ univ) : 0 ≤ w i^2 := sq_nonneg _
    apply lt_of_le_of_ne (sum_nonneg non)
    intro eq
    have z (i : Fin m) : w i = 0 := by
      have z := (sum_eq_zero_iff_of_nonneg non).mp eq.symm i (mem_univ i)
      nlinarith
    simpa [X,z] using b ⟨0,hM⟩
  let d := Real.sqrt a
  have pd : 0 < d := Real.sqrt_pos.mpr pa
  refine ⟨fun i => w i/d,⟨?_,?_⟩,fun k => ?_⟩
  · rw [←sum_div,c,zero_div]
  · simp only [div_pow,←sum_div]
    change a/d^2 = 1
    rw [Real.sq_sqrt pa.le,div_self pa.ne']
  · unfold X
    simp only [div_mul_eq_mul_div,←sum_div]
    exact div_neg_of_neg_of_pos (b k) pd

#print axioms vector
end
end J5Hull