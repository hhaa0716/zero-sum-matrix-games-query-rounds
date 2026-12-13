import T4Success

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def steps (n : ℕ) (s : ℝ) := ⌈1000000*(n:ℝ)/s^2⌉₊
def seed (n T : ℕ) := 12*T*Fintype.card (Pair n)+1
instance seedNZ (n T : ℕ) : NeZero (seed n T) := ⟨by unfold seed;omega⟩
def blank (n : ℕ) : Run n := ⟨0,0,0⟩

theorem size (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) :
    0 < (steps n s:ℝ) ∧ 1000000*n ≤ (steps n s:ℝ)*s^2 := by
  have h : 1000000*(n:ℝ)/s^2 ≤ (steps n s:ℝ) := Nat.le_ceil _
  have p := np n
  exact ⟨lt_of_lt_of_le (by positivity) h,(div_le_iff₀ (by positivity : 0 < s^2)).mp h⟩

theorem cap (n : ℕ) [NeZero n] {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    (↑(min (n*n) (3*steps n s)) : ℝ) ≤ 3000003*min ((n:ℝ)^2) (n/s^2) := by
  push_cast
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3000003)]
  apply le_min
  · apply (min_le_left ..).trans; nlinarith
  · apply (min_le_right ..).trans
    have a : 1 ≤ (n:ℝ)/s^2 := (le_div_iff₀ (by positivity : 0 < s^2)).mpr (by
      have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
      nlinarith)
    have b : (steps n s:ℝ) < 1000000*(n:ℝ)/s^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc] at b
    linarith

set_option maxHeartbeats 600000 in
theorem accuracy (g : Game n) {s : ℝ} (hs : 0<s) :
    let T := steps n s
    risk (seed n T) g T s (√(T:ℝ))⁻¹ T (blank n) ≤ 1/3 := by
  let T := steps n s
  let N := seed n T
  let η := (√(T:ℝ))⁻¹
  obtain ⟨hp,h⟩ := size n hs
  change (0:ℝ)<T at hp
  change 1000000*(n:ℝ) ≤ T*s^2 at h
  have hn := np n
  have he : 0 < η := by unfold η;positivity
  let c : Books := (⟨2*√(n:ℝ),0⟩,⟨2*√(n:ℝ),0⟩)
  have init : Inv g η 0 (blank n) c := by
    simp only [Inv,blank,c,Nat.cast_zero,zero_mul,sub_zero,mul_zero]
    exact ⟨start _,start _⟩
  apply (bound N hp he hs T (Nat.zero_add T) init).trans
  have e : value n c = 6*n := by
    dsimp [value,score,c]; nlinarith [Real.sq_sqrt hn.le]
  have a : η^2 * T = 1 := by
    unfold η;rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have b : 1000*√(n:ℝ) ≤ √(T:ℝ)*s := by
    have u : (1000*√(n:ℝ))^2 ≤ (√(T:ℝ)*s)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hn.le, Real.sq_sqrt hp.le];linarith
    nlinarith [show 0 < √(T:ℝ)*s by positivity]
  have equal : η*(T*s/2)*√(n:ℝ) = (√(T:ℝ)*s)*√(n:ℝ)/2 := by
    unfold η;field_simp;rw [Real.sq_sqrt hp.le]
  have den : 500*(n:ℝ) ≤ η*(T*s/2)*√(n:ℝ) := by
    rw [equal]
    nlinarith [mul_le_mul_of_nonneg_right b (sqrt_nonneg (n:ℝ)),Real.sq_sqrt hn.le]
  have f : (value n c + T*(24*η^2*n))/(η*(T*s/2)*√(n:ℝ)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : 0 < η*(T*s/2)*√(n:ℝ)),e]
    linarith [congrArg (fun y : ℝ => y*n) a]
  have r : (T:ℝ)*((Fintype.card (Pair n):ℝ)/N) ≤ 1/12 := by
    have p : 0 < (N:ℝ) := np N
    rw [← mul_div_assoc,div_le_iff₀ p]
    unfold N seed;push_cast;linarith
  exact (add_le_add f r).trans (by norm_num)

#print axioms size
#print axioms cap
#print axioms accuracy
end
end Bandit

