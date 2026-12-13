import J5State
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable {m h : ℕ}
abbrev Word (h : ℕ) := Fin h → Bool
abbrev R (m k h : ℕ) := Fin m ⊕ (Word k × Word h) ⊕ (Word k × Fin k)
abbrev C (k h : ℕ) := Fin k × Word h

theorem card (h : ℕ) : Fintype.card (Word h) = 2^h := by simp [Word]

def coeff (q x : Word h) := ∏ i, if q i then rad (x i) else 1
def neutral (h : ℕ) : Word h := fun _ => false

theorem basic (x : Word h) : coeff (neutral h) x = 1 := by simp [coeff,neutral]

theorem unit (q x : Word h) : (coeff q x)^2 = 1 := by
  rw [coeff,← Finset.prod_pow]
  exact prod_eq_one (fun i _ => by unfold rad;split_ifs <;>norm_num)

theorem balanced {q : Word h} (ne : q ≠ neutral h) : ∑ j, coeff q j = 0 := by
  have ex : ∃ i, q i = true := by
    by_contra! no
    exact ne (by funext i;simp [neutral,no])
  obtain ⟨i,hi⟩ := ex
  unfold coeff
  rw [← Fintype.prod_sum (fun i b => if q i then rad b else 1)]
  exact prod_eq_zero (mem_univ i) (by simp [hi,rad])

theorem orthogonal (x y : Word h) :
    ∑ q, coeff q x * coeff q y = if x=y then width (Word h) else 0 := by
  by_cases ne : x=y
  · subst y;simp [←sq,unit,width]
  rw [if_neg ne]
  have ex : ∃ i, x i ≠ y i := by by_contra! h;exact ne (funext h)
  obtain ⟨i,hi⟩ := ex
  let f (i : Fin h) (b : Bool) := (if b then rad (x i) else 1)*(if b then rad (y i) else 1)
  have eq (q : Word h) : coeff q x * coeff q y = ∏ i, f i (q i) := by
    unfold coeff f;rw [prod_mul_distrib]
  simp only [eq]
  rw [← Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ i)
  cases a : x i <;> cases b : y i <;> simp [a,b] at hi <;> norm_num [f,rad,a,b]

def tag (x : ℝ) : Bool := if x = 1 then true else false
theorem label {x : ℝ} (e : x^2=1) : rad (tag x) = x := by
  unfold tag rad
  by_cases eq : x = 1
  · simp [eq]
  · have m := (mul_eq_zero.mp (show (x-1)*(x+1)=0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr eq)
    simp [eq]
    linarith

def signal (z : Hidden k (Word h)) (c : C k h) := observe c.2 (z c.1)
def carrier (a : Word k) (q : Word h) (c : C k h) :=
  if q=neutral h then 0 else rad (a c.1)*coeff q c.2
def exchange [NeZero k] (a : Word k) (l : Fin k) (c : C k h) :=
  (rad (a (c.1+l))-rad (a c.1))/2

theorem scale (z : Hidden k (Word h)) : ∑ c, signal z c = S z := by
  rw [Fintype.sum_prod_type]
  simp [signal,observe,S]

theorem zero (a : Word k) (q : Word h) : ∑ c, carrier a q c = 0 := by
  by_cases e : q=neutral h
  · simp [carrier,e]
  rw [Fintype.sum_prod_type]
  simp only [carrier,if_neg e,←mul_sum,balanced e,mul_zero,sum_const_zero]

theorem cancel [NeZero k] (a : Word k) (l : Fin k) :
    ∑ c : C k h, exchange a l c = 0 := by
  rw [Fintype.sum_prod_type_right]
  have eq : (∑ i, rad (a (i+l))) = ∑ i, rad (a i) :=
    Equiv.sum_comp (Equiv.addRight l) (fun i => rad (a i))
  simp only [exchange,←sum_div,sum_sub_distrib,eq,sub_self,zero_div,sum_const_zero]

def tune (z : Hidden k (Word h)) (q : Word h) (g : Fin k) :=
  tag (-(rad (z g).2) * coeff q (z g).1)
def voice (z : Hidden k (Word h)) (g : Fin k) := (z g).2

theorem invert (z : Hidden k (Word h)) (c : C k h) :
    (∑ q, carrier (tune z q) q c) =
      rad (z c.1).2 - width (Word h)*signal z c := by
  let x := (z c.1).1
  let y := rad (z c.1).2
  have e (q : Word h) : carrier (tune z q) q c =
      (if q=neutral h then y else 0) - y * (coeff q x * coeff q c.2) := by
    by_cases ne : q=neutral h
    · subst q;simp [carrier,basic]
    have u : (-y * coeff q x)^2 = 1 := by
      rw [mul_pow,unit,mul_one,neg_sq]; unfold y rad;split <;> norm_num
    rw [carrier,if_neg ne,if_neg ne]
    change rad (tag (-y * coeff q x)) * _ = _
    rw [label u];ring
  simp only [e,sum_sub_distrib,←mul_sum,orthogonal,sum_ite_eq',mem_univ,ite_true]
  unfold signal observe x y
  by_cases ne : (z c.1).1 = c.2
  · rw [if_pos ne,if_pos ne.symm];ring
  · rw [if_neg ne,if_neg (Ne.symm ne)];ring

theorem transfer [NeZero k] (z : Hidden k (Word h)) (c : C k h) :
    (∑ l, exchange (voice z) l c) =
      (S z - k*rad (z c.1).2)/2 := by
  have eq : (∑ l, rad (voice z (c.1+l))) = S z :=
    Equiv.sum_comp (Equiv.addLeft c.1) (fun i => rad (z i).2)
  simp only [exchange,←sum_div,sum_sub_distrib,eq,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  rfl

#print axioms invert
#print axioms transfer
end
end J5Hard