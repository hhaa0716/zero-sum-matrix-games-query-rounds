import M5Interface
import U3Det
import S3Cancel

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

structure Flow (n : ℕ) where
  W : Weights n
  f : ℕ → Cell n
  ok : Prop

def on (S : Team n) (c : Cell n) := (true,c.1) ∈ S ∧ (false,c.2) ∈ S
def mass (S : Team n) (W : Weights n) (i : Label n) := if i ∈ S then W i else 0
def prodW (S : Team n) (W : Weights n) (c : Cell n) := mass S W (true,c.1)*mass S W (false,c.2)
def total (S : Team n) (W : Weights n) := ∑ c, prodW S W c

def nextW (η : ℝ) (S : Team n) (W : Weights n) (A : Board n) (c : Cell n) (i : Label n) :=
  max 1 (W i + η*gain A c i*mass S W i)
def move (η : ℝ) (S : Team n) (A : Board n) (t : ℕ) (x : Flow n) (c : Cell n) : Flow n :=
  ⟨nextW η S x.W A c,Function.update x.f t c,x.ok ∧ loss x.W < 1⟩
def credit (x : Flow n) := if x.ok then min 1 (loss x.W) else 1

def Sound (x : Flow n) := ∀ i, 1 ≤ x.W i
def cost (η : ℝ) (S : Team n) (A : Board n) (t : ℕ) (x : Flow n) (c : Cell n) :=
  credit (move η S A t x c) - credit x - 2*n/(n:ℝ)^4

theorem soundMove (η : ℝ) (S : Team n) (A : Board n) (t : ℕ) (x : Flow n) (c : Cell n) :
    Sound (move η S A t x c) := fun _ => le_max_left _ _

theorem lo {x : Flow n} (hx : Sound x) : 0 ≤ credit x := by
  have v : 0 ≤ loss x.W :=
    div_nonneg (sum_nonneg fun i _ => zero_le_one.trans (hx i)) (by positivity)
  unfold credit;split <;> simp [v]

theorem hi (x : Flow n) : credit x ≤ 1 := by unfold credit;split <;> simp

theorem cost_hi {x : Flow n} (hx : Sound x) (η : ℝ) (S : Team n) (A : Board n)
    (t : ℕ) (c : Cell n) : cost η S A t x c ≤ 1 := by
  unfold cost
  exact (sub_le_self _ (by positivity)).trans ((sub_le_self _ (lo hx)).trans (hi _))

theorem mass_ok {x : Flow n} (hx : Sound x) (S : Team n) (i : Label n) :
    0 ≤ mass S x.W i ∧ mass S x.W i ≤ x.W i := by
  have e := hx i
  unfold mass;split <;> constructor <;> linarith

theorem prod_nn {x : Flow n} (hx : Sound x) (S : Team n) (c : Cell n) :
    0 ≤ prodW S x.W c :=
  mul_nonneg (mass_ok hx S _).1 (mass_ok hx S _).1

theorem track {x : Flow n} (hx : Sound x) (he : 0 < η) (hu : η ≤ 1/16)
    (h : 0<J) (a : Grid n J) (S : Team n) (c : Cell n) (i : Label n) :
    let y := nextW η S x.W (board a) c i
    log (x.W i) - 5/4*η ≤ log y ∧ log y ≤ log (x.W i)+5/4*η ∧
    (i ∈ S → log (x.W i) + η*gain (board a) c i - 2*η^2 ≤ log y) := by
  have px : 0<x.W i := zero_lt_one.trans_le (hx i)
  have g := gain_bound_grid a h c i
  obtain ⟨gl,gr⟩ := abs_le.mp g
  dsimp only [nextW]
  by_cases en : i ∈ S
  · simp only [mass,if_pos en,show x.W i + η*gain (board a) c i*x.W i =
      x.W i*(1+η*gain (board a) c i) by ring]
    have pl : 0 < 1+η*gain (board a) c i := by nlinarith
    have f := Real.log_le_log (mul_pos px pl) (le_max_right (1:ℝ) _)
    rw [Real.log_mul px.ne' pl.ne'] at f
    have l := Thin.log_lower he (by linarith) g
    refine ⟨by nlinarith,?_,fun _ => by linarith⟩
    rcases max_choice (1:ℝ) (x.W i*(1+η*gain (board a) c i)) with u|u
    · rw [u,log_one]; linarith [log_nonneg (hx i)]
    · rw [u,Real.log_mul px.ne' pl.ne']
      nlinarith [Real.log_le_sub_one_of_pos pl]
  · simp only [mass,if_neg en,mul_zero,add_zero,max_eq_right (hx i)]
    exact ⟨by linarith,by linarith,fun h => (en h).elim⟩

theorem cost_avg {x : Flow n} (hx : Sound x) (he : 0 < η) (hu : η ≤ 1/16)
    (h : 0<J) (a : Grid n J) (S : Team n) (t : ℕ) :
    ∑ c, prodW S x.W c * cost η S (board a) t x c ≤ 0 := by
  by_cases act : x.ok ∧ loss x.W < 1
  swap
  · have full : credit x = 1 := by
      unfold credit
      split
      · rename_i ok;exact min_eq_left (le_of_not_gt fun l => act ⟨ok,l⟩)
      · rfl
    apply sum_nonpos
    intro c _
    apply mul_nonpos_of_nonneg_of_nonpos (prod_nn hx S c)
    rw [cost,full]
    exact (sub_nonpos.mpr (hi _)).trans' (sub_le_self _ (by positivity))
  let u := mass S x.W
  have f (c : Cell n) :
      cost η S (board a) t x c ≤ (∑ i, gain (board a) c i*u i)*η/(n:ℝ)^4 := by
    let y := nextW η S x.W (board a) c
    have yi (i) : y i ≤ x.W i + η*(gain (board a) c i*u i)+1 := by
      have g := (abs_le.mp (gain_bound_grid a h c i)).1
      have z : 0≤u i := (mass_ok hx S i).1
      have l : u i ≤ x.W i := (mass_ok hx S i).2
      have o : -u i ≤ gain (board a) c i*u i := by nlinarith
      unfold y nextW
      rw [max_le_iff]
      refine ⟨?_,by unfold u;linarith⟩
      nlinarith
    have b := sum_le_sum (s:=univ) (fun i _ => yi i)
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ] at b
    simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at b
    have l : credit (move η S (board a) t x c) ≤ loss y := by
      rw [credit,if_pos (show (move η S (board a) t x c).ok from act)];exact min_le_right _ _
    have z : credit x = loss x.W := by rw [credit,if_pos act.1,min_eq_right act.2.le]
    rw [cost,z]
    apply le_trans (sub_le_sub (sub_le_sub l le_rfl) le_rfl)
    unfold loss
    rw [←sub_div,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply (sum_le_sum (s:=univ) fun c _ =>
    mul_le_mul_of_nonneg_left (f c) (prod_nn hx S c)).trans
  simp only [←mul_div_assoc,←mul_assoc,←sum_div,←sum_mul]
  change (∑ c, u (true,c.1)*u (false,c.2)*(∑ i, gain (board a) c i*u i))*η/(n:ℝ)^4 ≤ 0
  rw [cell_zero,zero_mul,zero_div]

#print axioms cost_avg
#print axioms track
end
end Review.Engine
