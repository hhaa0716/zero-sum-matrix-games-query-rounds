import GapEndLowerParam

/-! Move the public identity block so that the strong value is exactly
1/(ceil(log N)-1). The weak value remains zero. -/
namespace Paper01.GapEndLowerParam
open Filter

theorem sharp_denominator {N : ℕ} {x : ℝ} (s : Scale N x) (hx : 4 ≤ x) :
    ∃ l : ℕ, 0 < l ∧ s.m^s.r+l ≤ N ∧ s.r+l = ⌈x⌉₊-1 ∧
      x-1 ≤ (s.r:ℝ)+l ∧ (s.r:ℝ)+l < x := by
  let M := ⌈x⌉₊-1
  have xp : 0 < x := by linarith
  have pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr xp
  have Mc : (M:ℝ) = (⌈x⌉₊:ℝ)-1 := by
    dsimp only [M]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have U : (M:ℝ) < x := by
    linarith only [Mc,Nat.ceil_lt_add_one xp.le]
  have D : x-1 ≤ (M:ℝ) := by linarith only [Mc,Nat.le_ceil x]
  have l1 : 1 ≤ (s.l:ℝ) := by exact_mod_cast s.lpos
  have rM : s.r < M := by exact_mod_cast (show (s.r:ℝ) < M by linarith only [s.denom.2,l1,D])
  let l := M-s.r
  have rflM : s.r+l = M := by change s.r+(M-s.r)=M; omega
  have er : (s.r:ℝ)+(l:ℝ) = M := by exact_mod_cast rflM
  have x9 : 2*x ≤ x^9 := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hx 8
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right p xp.le,xp.le]
  have limM : M ≤ s.m := by exact_mod_cast (show (M:ℝ) ≤ s.m by linarith only [s.large,x9,U])
  have lim := limM.trans (Nat.le_self_pow s.rpos.ne' s.m)
  have room := s.room
  refine ⟨l,by dsimp only [l]; omega,by omega,rflM,?_,?_⟩
  · simpa only [er] using D
  · simpa only [er] using U

theorem eventual_sharp :
    ∀ᶠ N : ℕ in atTop, ∃ s : Scale N (Real.log N), ∃ l : ℕ,
      0 < l ∧ s.m^s.r+l ≤ N ∧ s.r+l = ⌈Real.log N⌉₊-1 ∧
      Real.log N-1 ≤ (s.r:ℝ)+l ∧ (s.r:ℝ)+l < Real.log N := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventual_scale,lim.eventually_ge_atTop (4:ℝ)] with N h hx
  obtain ⟨s⟩ := h
  exact ⟨s,sharp_denominator s hx⟩

#print axioms sharp_denominator
#print axioms eventual_sharp
end Paper01.GapEndLowerParam
