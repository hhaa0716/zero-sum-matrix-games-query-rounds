import E3Cost
import E3Spread
import Edge2Uniform
import Edge2Balance
namespace RangeProof
open Real Filter Edge2
noncomputable section

def Sufficient (n : ℕ) (s : ℝ) : Prop :=
  ∃ (m d k l : ℕ) (p u ε : ℝ),
    0 < m ∧ 2*m ≤ n ∧ 0 < d ∧ 0 < k ∧ 0 ≤ u ∧ Strict p ∧ 0 < ε ∧
    ε ≤ (1/24)^2/(1+576*s^2)^d ∧ 144 ≤ l ∧ 8 ≤ l*s^2*ε ∧
    allowance s p u m d + (min (hullError m n k s p) (smoothError m n k s p) +
      spreadError n m l ε) ≤ 5/12 ∧ (1/230400)*F n s ≤ (m:ℝ)*d/8

theorem numeric : ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
    0 < s → s ≤ 1/48 → T ≤ (n:ℝ)*s^2 → Sufficient n s := by
  obtain ⟨T,hT,H⟩ := large_cutoff
  refine ⟨T,hT,?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually (eventually_ge_atTop T),eventually_ge_atTop 20,
    balanceNumeric] with n hn hn20 bal
  intro s hs hs' hnt
  have hn1 : 1 ≤ log n := hT.trans hn
  have hss : s^2 ≤ 1 := by nlinarith
  have hx : T ≤ D n s :=
    le_min hnt ((le_div_iff₀ (sq_pos_of_pos hs)).mpr
      ((mul_le_of_le_one_right (by linarith : 0 ≤ T) hss).trans hn))
  have hx0 : 0 < D n s := by linarith
  let y := fourth (D n s)
  obtain ⟨_,hy,hy'⟩ := H _ hx
  have hy0 : 0 < y := by unfold y fourth;positivity
  have he : y^4 = D n s := power4 hx0
  have ht : y^4 ≤ n*s^2 := he.le.trans (min_le_left _ _)
  have ht' : y^4 ≤ log n / s^2 := he.le.trans (min_le_right _ _)
  let m := n/4
  have hm : 0 < m := by unfold m;omega
  have hsz : 2*m ≤ n := by unfold m;omega
  have hmn : (n:ℝ) ≤ 5*m := by exact_mod_cast (show n ≤ 5*m by unfold m;omega)
  have hm4 : (m:ℝ) ≤ n/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    (by exact_mod_cast (show m*4 ≤ n by unfold m;omega))
  let d := ⌊log y/(576*s^2)⌋₊
  let k := ⌊y^2⌋₊
  obtain ⟨hd,hpow,hd'⟩ := floor_depth hy0 hy' hs (by linarith) d rfl
  obtain ⟨hk,hk',p,u,hp,hu,hkp,hcost⟩ :=
    cost hy hmn (k:=k) rfl (ht.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hss)) hpow
  have hlg : (k:ℝ)^2*s^2 ≤ log n := by
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mp
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2).trans (by rwa [← pow_mul])
  have hbal := bal m k s p hk hm4 hs hs' hlg hkp
  obtain ⟨l,ε,he0,small,hl,hscale,herr⟩ :=
    spread hy hs (by linarith) hmn ht hpow (H _ hnt).1
  exact ⟨m,d,k,l,p,u,ε,hm,hsz,hd,hk,hu,hp,he0,small,hl,hscale,
    by linarith only [hcost,hbal,herr],loss hy hd' hmn he hs⟩

theorem through_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1/48 →
      ∃ x : ℝ, s ≤ x ∧ x ≤ 1/48 ∧ Sufficient n x ∧ c * F n s ≤ (1/230400)*F n x := by
  obtain ⟨T,hT,E⟩ := numeric
  have ht : 0 < T := by linarith
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1/(460800*T),by positivity,?_⟩
  filter_upwards [E,logs.eventually (eventually_ge_atTop T),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2304*T))]
      with n he hn large
  intro s hs hs'
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog : 0 < log n := by linarith
  by_cases h : T ≤ (n:ℝ)*s^2
  · refine ⟨s,le_rfl,hs',he s hs hs' h,?_⟩
    have hd : 0 < D n s := by unfold D; positivity
    have hf : 0 ≤ F n s := mul_nonneg (by positivity) (log_nonneg (by linarith))
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num)
      (show (230400:ℝ) ≤ 460800*T by linarith)) hf
  let x := Real.sqrt (T/n)
  have hxx : x^2 = T/n := Real.sq_sqrt (by positivity)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hnx : (n:ℝ)*x^2 = T := by rw [hxx];field_simp
  have hxs : s ≤ x := (le_sqrt hs.le (by positivity)).mpr
    ((le_div_iff₀ hn0).mpr (by nlinarith))
  have h1 : x ≤ 1/48 := (sqrt_le_iff).mpr ⟨by norm_num,(div_le_iff₀ hn0).mpr (by linarith)⟩
  refine ⟨x,hxs,h1,he x hx h1 hnx.ge,?_⟩
  have hD : D n x = T := by
    unfold D
    rw [hnx,min_eq_left]
    rw [le_div_iff₀ (by positivity : 0 < x^2)]
    exact (mul_le_of_le_one_right ht.le (show x^2 ≤ 1 by nlinarith)).trans hn
  have hln : 1/2 ≤ log (1+D n x) := by
    rw [hD]
    have l := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/2 by norm_num)
    rw [one_div,Real.log_inv] at l
    have a := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ 1+T by linarith)
    norm_num at l
    linarith
  have hf : F n s ≤ (n:ℝ)^2 := by
    have hd : 0 < D n s := by unfold D;positivity
    have l : log (1+D n s) ≤ n*s^2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+D n s by positivity),
        show D n s ≤ n*s^2 from min_le_left ..]
    exact (mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ)/s^2 by positivity)).trans_eq
      (by field_simp)
  calc
    _ ≤ 1/(460800*T) * (n:ℝ)^2 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 1/230400 * ((n:ℝ)/x^2*(1/2)) := by rw [hxx];field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln (by positivity)) (by norm_num)

#print axioms numeric
#print axioms through_zero
end
end RangeProof

