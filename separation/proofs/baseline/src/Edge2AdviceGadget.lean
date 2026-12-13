import Edge2AdviceBoard
namespace Edge2.Advice
open Finset
noncomputable section
variable {N m r : ℕ} {a t : ℝ}

abbrev Rows (m r : ℕ) := (Fin m × Bool) ⊕ (Bool × Fin r)
abbrev Cols (N : ℕ) := Option (Bool × Fin N)
abbrev Mask (r N : ℕ) := Fin r → Fin N → Bool

def gadget [NeZero m] [NeZero N] (M : Mask r N) : CellMap m N (Rows m r) (Cols N) where
  addr
    | .inl (i,_),some (_,j) => (i,j)
    | _,_ => (0,0)
  mask
    | .inl (_,b),some _,x => if b then x else !x
    | .inl _,none,_ => false
    | .inr (c,g),some (b,j),_ => if b = c then !M g j else false
    | .inr _,none,_ => true

def join (z : Cols N → ℝ) (j : Fin N) := z (some (true,j))+z (some (false,j))
def mass (x : Vec N) := ∑ j, x j
def omitMass (M : Mask r N) (g : Fin r) (x : Vec N) := E x (fun j => bit (M g j))
def nz (z : Cols N → ℝ) (j : Fin N) := join z j / (1-z none)
def halves (t : ℝ) (z : Vec N) : Cols N → ℝ
  | none => 2*t/(1+2*t)
  | some (_,j) => z j/(2*(1+2*t))
def part (z : Cols N → ℝ) (b : Bool) (j : Fin N) := z (some (b,j))

theorem total (z : Cols N → ℝ) : ∑ j, z j = z none + mass (join z) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [mass,join,sum_add_distrib]
theorem nzDist {z : Cols N → ℝ} (hz : Dist z) (h : z none < 1) : Dist (nz z) := by
  have mh : mass (join z) = 1-z none := by linarith [hz.2,total z]
  refine ⟨fun j => div_nonneg (add_nonneg (hz.1 _) (hz.1 _)) (sub_nonneg.mpr h.le),?_⟩
  unfold nz
  rw [← sum_div,show ∑ j, join z j = 1-z none from mh,div_self (sub_pos.mpr h).ne']
theorem nzPay {z : Cols N → ℝ} (h : z none < 1) (x : Row N) :
    pay (join z) x = (1-z none)*pay (nz z) x := by
  have H := sub_pos.mpr h
  unfold pay nz
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by field_simp)

variable [NeZero m] [NeZero N]
theorem guard (M : Mask r N) (B : Board m N) (z : Cols N → ℝ) (b : Bool) (g : Fin r) :
    E z (val (gadget M) B (.inr (b,g))) =
      z none + mass (part z b) - omitMass M g (part z b) := by
  have neg (x : Bool) : bit (!x) = 1-bit x := by cases x <;> norm_num [bit]
  have e : bit false = 0 := by simp [bit]
  have e' : bit true = 1 := by simp [bit]
  unfold E
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [val,gadget,e,e',neg,part,mass,omitMass,E,mul_sub,sum_sub_distrib] <;> ring
theorem original (M : Mask r N) (B : Board m N) (z : Cols N → ℝ) (i : Fin m) (b : Bool) :
    E z (val (gadget M) B (.inl (i,b))) =
      if b then pay (join z) (B i) else mass (join z) - pay (join z) (B i) := by
  have neg (x : Bool) : bit (!x) = 1-bit x := by cases x <;> norm_num [bit]
  have e : bit false = 0 := by simp [bit]
  unfold E
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [val,gadget,e,neg,pay,mass,join,add_mul,mul_sub,
    sum_sub_distrib,sum_add_distrib]
  ring
#print axioms guard
#print axioms original
end
end Edge2.Advice