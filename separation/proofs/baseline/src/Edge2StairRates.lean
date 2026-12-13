import Edge2Stair
import C5Rates

namespace Edge2.Coarse.Stair
open Real MeasureTheory Filter RangeProof Complexity
open BinaryReduction.WholeWindow
noncomputable section
universe a
def level (s : ℝ) := ⌊1/(1-s)⌋₊
theorem depthOK (s : ℝ) (hs : 0<s) (hs' : s<1) :
    0 < level s ∧ s < 1-1/((level s:ℝ)+1) := by
  have e := sub_pos.mpr hs'
  have one : 1 ≤ 1/(1-s) := (le_div_iff₀ e).mpr (by linarith)
  have h : 1/(1-s) < (level s:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ e] at h
  refine ⟨Nat.floor_pos.mpr one,?_⟩
  have b : 1/((level s:ℝ)+1) < 1-s :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem superlinear (s : ℝ) (hs : 0<s) (hs' : s<1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type a} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      (HaltingColumn n μ s Q ∨ Finds n μ s Q) → B*n ≤ Q := by
  obtain ⟨l,h⟩ := depthOK s hs hs'
  obtain ⟨c,hc,H⟩ := lower.{a} _ l s hs h
  have up : Tendsto (fun n : ℕ => logN (level s+1) n) atTop atTop :=
    (diverges _).comp tendsto_natCast_atTop_atTop
  filter_upwards [H,up.eventually (eventually_ge_atTop (B/c))] with n hn big
  intro Ω m μ prob q alg
  rw [div_le_iff₀ hc] at big
  apply le_trans _ (hn s le_rfl μ alg)
  linarith only [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) n)]

theorem staircase (s : ℝ) (hs : 0<s) (hs' : s<1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) →
      c*n*logN (level s+1) n ≤ optimum P n D t s := by
  obtain ⟨l,h⟩ := depthOK s hs hs'
  obtain ⟨c,hc,H⟩ := lower.{0} _ l s hs h
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn1
  let : NeZero n := ⟨by omega⟩
  intro P good D t ht
  apply opt_lower good hs
  intro q alg
  obtain ⟨Ω,m,μ,prob,a⟩ := toColumn alg ht
  let := m
  let := prob
  exact hn s le_rfl μ a

theorem ratio (s : ℝ) (hs : 0<s) (hs' : s<1) {P V : Family}
    (h : Between P) (v : Between V) (D D' : InputClass) {t : BinaryReduction.WholeWindow.Task}
    (ht : t = .gap ∨ t = .both) :
    Tendsto (fun n => optimum P n D t s / optimum V n D' .value s) atTop atTop := by
  obtain ⟨c,hc,H⟩ := staircase s hs hs'
  have up : Tendsto (fun n : ℕ => logN (level s+1) n) atTop atTop :=
    (diverges _).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  let M := max b 0
  have hM : 0 ≤ M := le_max_right .. 
  filter_upwards [H,eventually_ge_atTop 1,
    up.eventually (eventually_ge_atTop (M*3000003/(c*s^2)))] with n hn hn1 big
  let : NeZero n := ⟨by omega⟩
  obtain ⟨lo,hi⟩ := estimate v hs hs' D' n
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hd : 0 < optimum V n D' .value s := lt_of_lt_of_le (by positivity) lo
  rw [div_le_iff₀ (by positivity)] at big
  apply le_trans (show b ≤ M from le_max_left ..)
  rw [le_div_iff₀ hd]
  apply (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))) hM).trans
  apply le_trans _ (hn P h D t ht)
  field_simp
  linarith
#print axioms superlinear
#print axioms staircase
#print axioms ratio
end
end Edge2.Coarse.Stair