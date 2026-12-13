import M5Signal

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

abbrev Vector (n : ℕ) := Label n → Signal
def aSum (l : ℝ) (D : Team n) (x : Vector n) := ∑ i ∈ D, upper l (x i)
def bSum (l : ℝ) (D : Team n) (x : Vector n) := ∑ i ∈ D, lower l (x i)
def tilt (W : ℝ) := 32*log W
def bank (W H : ℝ) (m t : ℕ) := exp (t*drift (tilt W) m)*H*W^4
def energy (W H : ℝ) (m t : ℕ) (D : Team n) (x : Vector n) :=
  aSum (tilt W) D x/bank W n m t + bSum (tilt W) D x/bank W H m t
def price (W : ℝ) := 3/W^4
def watch (D : Team n) (x : Vector n) := D.filter fun i => 1<(x i).z

theorem nn (l : ℝ) (D : Team n) (x : Vector n) :
    0 ≤ aSum l D x ∧ 0 ≤ bSum l D x := by
  constructor
  · exact sum_nonneg fun _ _ => (exp_pos _).le
  · apply sum_nonneg;intros;unfold lower;split <;> positivity

theorem energy_nn (hw : 0<W) (hh : 0<H) (m t : ℕ) (D : Team n) (x : Vector n) :
    0 ≤ energy W H m t D x := by
  obtain ⟨a,b⟩ := nn (tilt W) D x
  unfold energy bank
  positivity

theorem roll {a b c h : ℝ} (hw : 0<W) (hh : 0<h) (ha : 0 ≤ a)
    (hb : b ≤ exp (drift (tilt W) m)*(c+a*h)) :
    b/bank W h m (t+1) ≤ c/bank W h m t + a/W^4 := by
  let γ := drift (tilt W) m
  have u : 1 ≤ exp (t*γ) := one_le_exp_iff.mpr (by unfold γ drift;positivity)
  unfold bank
  rw [Nat.cast_succ,add_mul,one_mul,exp_add]
  field_simp
  unfold γ at *
  linarith only [hb,mul_le_mul_of_nonneg_right u (by positivity :
    0 ≤ a*h*exp (drift (tilt W) m))]

variable {X : Type} [Fintype X] {p : X → ℝ} {l : ℝ}

theorem expect_sum (D : Team n) (v : X → Vector n) (f : Signal → ℝ) :
    E p (fun b => ∑ i ∈ D, f (v b i)) = ∑ i ∈ D, E p (fun b => f (v b i)) := by
  simp only [E,mul_sum];rw [sum_comm]

theorem energy_step [NeZero n] (hw : 0<W) (hh : 0<H) (_hp : Prob p)
    (D : Team n) (x : Vector n) (v : X → Vector n)
    (small : ((watch D x).card:ℝ) ≤ H)
    (each : ∀ i ∈ D,
      E p (fun b => upper (tilt W) (v b i)) ≤
        exp (drift (tilt W) m)*(upper (tilt W) (x i)+1) ∧
      E p (fun b => lower (tilt W) (v b i)) ≤
        exp (drift (tilt W) m)*(lower (tilt W) (x i)+mark (1<(x i).z))) :
    E p (fun b => energy W H m (t+1) D (v b)) ≤ energy W H m t D x + price W := by
  have dc : (D.card:ℝ) ≤ 2*n := by
    have d := card_le_univ D
    simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at d
    exact_mod_cast d
  let z := exp (drift (tilt W) m)
  have a : E p (fun b => aSum (tilt W) D (v b)) ≤ z*(aSum (tilt W) D x+2*n) := by
    unfold aSum;rw [expect_sum]
    apply (sum_le_sum (fun i hi => (each i hi).1)).trans
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl dc) (exp_pos _).le
  have b : E p (fun b => bSum (tilt W) D (v b)) ≤ z*(bSum (tilt W) D x+1*H) := by
    unfold bSum;rw [expect_sum]
    apply (sum_le_sum (fun i hi => (each i hi).2)).trans
    rw [←mul_sum,sum_add_distrib,one_mul]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa [mark,←sum_filter,watch] using (add_le_add le_rfl small :
      (∑ i ∈ D, lower (tilt W) (x i))+((watch D x).card:ℝ) ≤ _)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have r := roll (t:=t) hw np (by norm_num : (0:ℝ) ≤ 2) a
  have s := roll (t:=t) hw hh (by norm_num : (0:ℝ) ≤ 1) b
  have div (u : X → ℝ) (k : ℝ) : E p (fun a => u a/k) = E p u/k := by
    simp only [E,←mul_div_assoc,←sum_div]
  unfold energy price
  rw [E_add,div,div]
  exact (add_le_add r s).trans_eq (by ring)

#print axioms energy_step
end
end Review.Scan
