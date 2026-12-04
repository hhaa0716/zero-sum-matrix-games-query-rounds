import TightGeometric
import TightParamBounds
import TightGeneralParams

namespace Paper01.TightGeometric
noncomputable section

private theorem total {f : ℝ} {T : ℕ} (hT : 0 < T) (hf : f ≤ 1 / (48*(T:ℝ))) :
    (2*(T:ℝ))*f ≤ 1/12 := by
  have h0 : 0 < (T:ℝ) := by exact_mod_cast hT
  calc
    _ ≤ (2*(T:ℝ))*(1 / (48*(T:ℝ))) := by gcongr
    _ = (1/24:ℝ) := by field_simp; ring
    _ ≤ _ := by norm_num

theorem tail_actual {n : ℕ} {s : ℝ} (hn : 24≤n) (hx : 1≤TightGeneralParams.x n)
    (hs : 0<s) (hs1 : s≤1) :
    0 < TightGeneralParams.draws n s ∧
    (2*(TightGeneralParams.steps n s:ℝ))*(1-1/TightGeneralParams.envelope n s)^
      (TightGeneralParams.draws n s) ≤ 1/12 := by
  obtain ⟨hw,hb,hh,hd,_⟩ := TightGeneralParams.finite hn hx hs hs1
  have hT : 0 < TightGeneralParams.steps n s := Nat.mul_pos hb hw
  have h48 : 1 < 48*(TightGeneralParams.steps n s:ℝ) := by
    have ht : (1:ℝ) ≤ TightGeneralParams.steps n s := by exact_mod_cast hT
    linarith
  have hlog := Real.log_pos h48
  have hH : 0 < TightGeneralParams.envelope n s := by linarith
  have hdraw : 0 < (TightGeneralParams.draws n s:ℝ) :=
    (mul_pos hH hlog).trans_le hd
  exact ⟨by exact_mod_cast hdraw, total hT (fail_log hh hT hd)⟩

theorem tail_direct {n : ℕ} (hn : 24≤n) (hx : 1≤TightParams.x n) :
    0 < TightParams.draws n ∧
    (2*(TightParams.steps n:ℝ))*(1-1/TightParams.envelope n)^(TightParams.draws n)
      ≤ 1/12 := by
  obtain ⟨_,_,hw,hb,hh,hd,_⟩ := TightParams.finite hn hx
  have hT : 0 < TightParams.steps n := Nat.mul_pos hb hw
  exact ⟨(TightParams.tail_budget hn hx).1, total hT (fail_linear hh hT hd)⟩

#print axioms tail_actual
#print axioms tail_direct
end
end Paper01.TightGeometric
