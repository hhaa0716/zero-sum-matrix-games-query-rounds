import J5Net
import Edge2Shatter

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

abbrev Slice (m t : ℕ) := {A : Finset (Fin m) // A.card=t}
abbrev Vec (m : ℕ) := Fin m → ℝ
def z (A : Slice m t) (i : Fin m) := flag (i ∈ A.val)
def X (w : Vec m) (A : Slice m t) := ∑ i, w i * z A i

def rand (α : Type) [Fintype α] [Nonempty α] : Law α where
  wt _ := 1/(Fintype.card α:ℝ)
  nn _ := by positivity
  norm := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)

theorem zsum (A : Slice m t) : ∑ i, z A i = t := by
  rw [←sum_subset (subset_univ A.val) (f:=z A) (fun i _ h => flag_no h)]
  rw [sum_congr (f:=z A) rfl (g:=fun _ => (1:ℝ)) (fun i hi => flag_yes hi),
      sum_const,A.property,nsmul_eq_mul,mul_one]

theorem zs (A : Slice m t) (i : Fin m) : z A i ^ 2 = z A i := by
  unfold z flag;split <;> norm_num

def sw (i j : Fin m) (A : Slice m t) : Slice m t :=
  ⟨A.val.map (Equiv.swap i j).toEmbedding,by rw [card_map,A.property]⟩

theorem twice (i j : Fin m) : Function.Involutive (sw (t:=t) i j) := by
  intro A
  apply Subtype.ext
  ext k
  change k ∈ (A.val.map _).map _ ↔ k ∈ A.val
  rw [map_map]
  have e : (Equiv.swap i j).toEmbedding.trans (Equiv.swap i j).toEmbedding =
      Function.Embedding.refl (Fin m) := by ext a;simp
  rw [e,map_refl]

theorem zsw (i j k : Fin m) (A : Slice m t) : z (sw i j A) k = z A (Equiv.swap i j k) := by
  have e : k ∈ (sw i j A).val ↔ Equiv.swap i j k ∈ A.val := by
    rw [sw,mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩;simpa using ha
    · intro h;exact ⟨_,h,by simp⟩
  simp only [z,e]

theorem exchange (w : Vec m) (A : Slice m t) (i j : Fin m) :
    X w A - X w (sw i j A) = (w i-w j)*(z A i-z A j) := by
  by_cases ne : i = j
  · subst j;simp [X,zsw]
  rw [X,X,←sum_sub_distrib]
  have e (k : Fin m) :
      w k*z A k - w k*z (sw i j A) k =
      (if k=i then w i*(z A i-z A j) else 0) +
      (if k=j then w j*(z A j-z A i) else 0) := by
    rw [zsw]
    by_cases a : k=i
    · simp [a,ne]; ring
    by_cases b : k=j
    · simp [b,Ne.symm ne];ring
    simp [Equiv.swap_apply_of_ne_of_ne a b,a,b]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

def delta (w : Vec m) (A : Slice m t) (i j : Fin m) := X w A - X w (sw i j A)
structure Unit (w : Vec m) : Prop where
  center : ∑ i, w i = 0
  norm : ∑ i, w i ^ 2 = 1

variable {w : Vec m}
theorem Unit.first (h : Unit w) (A : Slice m t) :
    ∑ i, ∑ j, delta w A i j = 2*m*X w A := by
  have e (i j : Fin m) : delta w A i j = w i*z A i - w j*z A i - w i*z A j + w j*z A j := by
    rw [delta,exchange];ring
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← sum_mul,← mul_sum,h.center,zsum,zero_mul,mul_zero,X]
  ring

theorem Unit.upper (h : Unit w) (A : Slice m t) :
    ∑ i, ∑ j, delta w A i j ^ 2 ≤ 2*m := by
  have e (i j : Fin m) : delta w A i j ^ 2 ≤ w i^2+w j^2-2*w i*w j := by
    have h1 : (z A i-z A j)^2 ≤ 1 := by
      unfold z flag;split_ifs <;> norm_num
    rw [delta,exchange,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans_eq (by ring)
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => e i j))).trans_eq
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← mul_sum,h.center,h.norm,mul_zero]
  ring

theorem vary (lo : m ≤ 3*t) (hi : 3*t ≤ 2*m) (A : Slice m t) (i : Fin m) :
    (m:ℝ)/3 ≤ ∑ j, (z A i-z A j)^2 := by
  have e (j : Fin m) : (z A i-z A j)^2 = z A i+z A j-2*z A i*z A j := by
    nlinarith [zs A i,zs A j]
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← mul_sum,zsum]
  have h1 : (m:ℝ) ≤ 3*t := by exact_mod_cast lo
  have h2 : 3*(t:ℝ) ≤ 2*m := by exact_mod_cast hi
  unfold z flag;split <;> linarith

theorem Unit.lower (h : Unit w) (lo : m ≤ 3*t) (hi : 3*t ≤ 2*m) (A : Slice m t) :
    2*(m:ℝ)/3 ≤ ∑ i, ∑ j, delta w A i j ^ 2 := by
  let g (i j : Fin m) := w i^2*(z A i-z A j)^2
  have p : (m:ℝ)/3 ≤ ∑ i, ∑ j, g i j := by
    unfold g
    simp only [← mul_sum]
    apply le_trans _ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (vary lo hi A i) (sq_nonneg (w i)))
    rw [←sum_mul,h.norm,one_mul]
  have e (i j : Fin m) :
      delta w A i j ^ 2 = g i j + g j i - 2*(w i*z A i)*w j -
        2*w i*(w j*z A j) + 4*(w i*z A i)*(w j*z A j) := by
    unfold g delta;rw [exchange]
    linear_combination -2*w i*w j*(zs A i) + -2*w i*w j*(zs A j)
  have f : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := sum_comm
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h.center,
    zero_mul,mul_zero,f,sum_const_zero]
  nlinarith [sq_nonneg (∑ i, w i * z A i)]

#print axioms Unit.lower
#print axioms Unit.upper
end
end J5Hull