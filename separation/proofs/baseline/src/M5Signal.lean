import M5Asymptotic

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

structure Signal where
  r : ℝ
  b : ℝ
  z : ℝ

def add (r y : ℝ) := if 1 < r then r else max 0 (r+y)
def update (v : Signal) (g y : ℝ) : Signal :=
  ⟨add v.r y, if 1 < v.r then v.b else max 0 (v.b+g), v.z+g⟩

def upper (l : ℝ) (v : Signal) := exp (l*(v.r-v.b))
def lower (l : ℝ) (v : Signal) := if v.z ≤ 2 ∨ 1<v.r then 0 else exp (l*(v.z-v.r-2))
def drift (l : ℝ) (m : ℕ) := l^2/(8*m)

theorem upper_bound (v : Signal) (g y l : ℝ) (hl : 0≤l) (h : v.r≤1) :
    upper l (update v g y) ≤ 1+upper l v*exp (l*(y-g)) := by
  simp only [upper,update,add,if_neg (not_lt.mpr h),←exp_add]
  rcases max_choice (0:ℝ) (v.r+y) with a|a
  · rw [a]
    have u : l*(0-max 0 (v.b+g)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (le_max_left _ _))
    exact (exp_le_one_iff.mpr u).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [a]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply exp_monotone
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (v.b+g)) hl]

theorem lower_bound (v : Signal) (g y l : ℝ) (hl : 0≤l) (h : v.r≤1)
    (hg : g≤1) (hr : 0 ≤ v.r) :
    lower l (update v g y) ≤ (lower l v+mark (1<v.z))*exp ((-l)*(y-g)) := by
  have l0 : 0 ≤ lower l v := by unfold lower;split <;> positivity
  unfold lower at *
  have f : update v g y = ⟨max 0 (v.r+y),max 0 (v.b+g),v.z+g⟩ := by
    simp [update,add,not_lt.mpr h]
  rw [f]
  split
  · exact mul_nonneg (add_nonneg l0 (mark_nn _)) (exp_pos _).le
  · rename_i large
    have a : 1<v.z := by
      by_contra! he; exact large (Or.inl (by dsimp;linarith))
    have b := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (v.r+y)) hl
    by_cases z : v.z≤2
    · simp only [if_pos (show v.z≤2 ∨ 1<v.r from Or.inl z),mark,if_pos a,zero_add,one_mul]
      apply exp_monotone
      linarith only [b,mul_le_mul_of_nonneg_left z hl,mul_nonneg hl hr]
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mark_nn _))
        (exp_pos _).le)
      rw [if_neg (not_or.mpr ⟨z,not_lt.mpr h⟩),←exp_add]
      apply exp_monotone
      linarith only [b]

theorem mgf (v : Signal) (hK : 0<K) (hm : 0<m) (l : ℝ) (hl : 0≤l)
    (u : Fin K → ℝ) (hu : ∀ j,u j ∈ Set.Icc (0:ℝ) 1) (z : ℝ) (hg : E (uniform K) u-z ≤ 1) (hr : 0 ≤ v.r) :
    let g := E (uniform K) u-z
    let p := tuple m (uniform K)
    let V := fun a : Fin m → Fin K => update v g (empirical (bag a) u-z)
    E p (fun a => upper l (V a)) ≤ exp (drift l m)*(upper l v+1) ∧
    E p (fun a => lower l (V a)) ≤ exp (drift l m)*(lower l v+mark (1<v.z)) := by
  have hp := iid_prob (uniform_prob hK) m
  have dl := Real.one_le_exp_iff.mpr (by unfold drift; positivity : 0 ≤ drift l m)
  let g := E (uniform K) u-z
  let f (a : Fin m → Fin K) := empirical (bag a) u-z
  have c (a) : f a-g=empirical (bag a) u-E (uniform K) u := sub_sub_sub_cancel_right .. 
  have l0 : 0 ≤ lower l v := by unfold lower;split <;> positivity
  have p0 : 0 ≤ upper l v := (exp_pos _).le
  by_cases h : 1<v.r
  · have eq (a) : upper l (update v g (f a)) = upper l v := by simp [upper,update,add,h]
    have no (a) : lower l (update v g (f a)) = 0 := by simp [lower,update,add,h]
    dsimp only
    change E (tuple m (uniform K)) (fun a => upper l (update v g (f a))) ≤ _ ∧
      E (tuple m (uniform K)) (fun a => lower l (update v g (f a))) ≤ _
    simp only [eq,no,E_const hp]
    exact ⟨by nlinarith,mul_nonneg (exp_pos _).le (add_nonneg l0 (mark_nn _))⟩
  have le := le_of_not_gt h
  constructor
  · apply (E_mono hp (fun a => upper_bound v g (f a) l hl le)).trans
    simp only [c,E_add,E_mul,E_const hp]
    have w := iid_mgf (uniform_prob hK) hu hm l
    unfold drift at *
    nlinarith only [dl,mul_le_mul_of_nonneg_left w p0]
  · apply (E_mono hp (fun a => lower_bound v g (f a) l hl le hg hr)).trans
    simp only [c,E_mul]
    rw [mul_comm (exp _)]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg l0 (mark_nn _))
    have w := iid_mgf (uniform_prob hK) hu hm (-l)
    rw [neg_sq] at w
    exact w

#print axioms mgf
end
end Review.Scan
