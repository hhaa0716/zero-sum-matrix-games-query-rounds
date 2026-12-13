import E3Growth

namespace RangeProof
open Real
theorem lowerLog {x : ℝ} (h : 0 ≤ x) : x/(1+x) ≤ log (1+x) := by
  have p : 0 < 1+x := by linarith
  have q := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at q
  have e : x/(1+x) = 1-(1+x)⁻¹ := by field_simp;ring
  linarith

theorem upperLog {x b : ℝ} (h : 0 ≤ x) (hb : 1 ≤ b) :
    log (1+b*x) ≤ b*log (1+x) := by
  have p : 0 < 1+x := by linarith
  have a : 0<b := by linarith
  have u : 0 < 1+b*x := by positivity
  have q := log_le_sub_one_of_pos (div_pos u p)
  rw [log_div u.ne' p.ne'] at q
  have e : (1+b*x)/(1+x)-1 = (b-1)*(x/(1+x)) := by field_simp;ring
  nlinarith [mul_le_mul_of_nonneg_left (lowerLog h) (sub_nonneg.mpr hb)]

theorem sat {N : ℕ} {T a : ℝ} (ht : 1 ≤ T) (hg : 1 ≤ log N) (ha : 0 < a) (ha1 : a ≤ 1)
    (hl : (N:ℝ)*a^2 ≤ T) : (N:ℝ)^2 ≤ 2*T*F N a := by
  have p : 0 < T := by linarith
  have h : 1 ≤ log N / a^2 := by rw [le_div_iff₀ (by positivity : 0<a^2)];nlinarith
  have k : (N:ℝ)*a^2/T ≤ D N a := le_min (div_le_self (by positivity) ht)
    (((div_le_one p).mpr hl).trans h)
  have kt := (div_le_one p).mpr hl
  have h0 : 0 ≤ (N:ℝ)*a^2/T := by positivity
  have l := (lowerLog h0).trans (log_le_log (by positivity) (add_le_add le_rfl k))
  have lo : (N:ℝ)*a^2/T/2 ≤ log (1+D N a) := by
    apply le_trans _ l
    exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith)
  unfold F
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (N:ℝ)/a^2)) (by positivity : 0 ≤ 2*T))
  exact le_of_eq (by field_simp)

theorem resize {n N : ℕ} {L T s a : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hn : N ≤ n)
    (hn' : (n:ℝ) ≤ L*N) (hl : L ≤ (N:ℝ)) (hg : 1 ≤ Real.log N)
    (hs : 0 < s) (ha : s ≤ a) (ha1 : a ≤ 1) (ha' : a ≤ max (L*s) (Real.sqrt (T/N))) :
    F n s ≤ (4*L^5*T)*F N a := by
  have hl0 : 0 < L := by linarith
  have ht0 : 0 < T := by linarith
  have hp : 0 < (N:ℝ) := by linarith
  have ha0 := hs.trans_le ha
  have gn := hg.trans (log_le_log hp (Nat.cast_le.mpr hn))
  have b : 0 ≤ D N a := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  have nn : 0 ≤ F N a := mul_nonneg (by positivity) (log_nonneg (by linarith))
  rcases le_max_iff.mp ha' with h|h
  · have scale : a^2 ≤ L^2*s^2 := by rw [← mul_pow];gcongr
    have ln : log n ≤ 2*log N := by
      have e := Real.log_le_log (hp.trans_le (Nat.cast_le.mpr hn))
        (hn'.trans (show L*N ≤ (N:ℝ)^2 by nlinarith))
      rw [log_pow] at e;push_cast at e;exact e
    have x : D n s ≤ 2*L^2*D N a := by
      unfold D
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*L^2)]
      apply le_min
      · apply (min_le_left ..).trans
        calc
          _ ≤ (L*N)*a^2 := by gcongr
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show L ≤ 2*L^2 by nlinarith) (show 0 ≤ (N:ℝ)*a^2 by positivity)]
      · apply (min_le_right ..).trans
        rw [← mul_div_assoc,div_le_div_iff₀ (by positivity : 0<s^2) (by positivity : 0<a^2)]
        have z : 0 ≤ log n := by linarith
        nlinarith [mul_le_mul ln scale (sq_nonneg a) (by linarith : 0 ≤ 2*log N)]
    have u : 0 ≤ D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    have v := (log_le_log (show 0 < 1+D n s by linarith) (add_le_add le_rfl x)).trans
      (upperLog b (by nlinarith : 1 ≤ 2*L^2))
    have w : (n:ℝ)/s^2 ≤ L^3*(N/a^2) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity : 0<s^2) (by positivity : 0<a^2)]
      apply (mul_le_mul hn' scale (sq_nonneg a) (by positivity)).trans_eq
      ring
    apply (mul_le_mul w v (log_nonneg (by linarith)) (by positivity)).trans
    calc
      _ = (2*L^5)*F N a := by unfold F;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ 4*T by linarith) (show 0 ≤ L^5 by positivity)]) nn
  · have uk : (N:ℝ)*a^2 ≤ T := by
      have e := (le_sqrt ha0.le (by positivity)).mp h
      linarith [(le_div_iff₀ hp).mp e]
    have u : 0 ≤ D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    have l : log (1+D n s) ≤ n*s^2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+D n s by positivity),
        show D n s ≤ n*s^2 from min_le_left ..]
    calc
      _ ≤ (n:ℝ)/s^2 * (n*s^2) := mul_le_mul_of_nonneg_left l (by positivity)
      _ = (n:ℝ)^2 := by field_simp
      _ ≤ (L*N)^2 := by gcongr
      _ = L^2 * (N:ℝ)^2 := mul_pow .. 
      _ ≤ L^2 * (2*T*F N a) := mul_le_mul_of_nonneg_left (sat hT hg ha0 ha1 uk) (sq_nonneg _)
      _ ≤ _ := by
        have l5 : L^2 ≤ L^5 := pow_le_pow_right₀ hL (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right l5 (show 0 ≤ T*F N a by positivity),
          show 0 ≤ L^2*T*F N a by positivity]

#print axioms resize
end RangeProof

