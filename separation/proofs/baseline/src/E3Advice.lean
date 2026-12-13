import E3Cost
import E3Spread
import Edge2Uniform
import Edge2Balance
namespace RangeProof
open Real Filter Edge2
noncomputable section

def Strong (n : ℕ) (s : ℝ) : Prop :=
  ∃ (m d k l : ℕ) (p u ε : ℝ),
    0 < m ∧ 2*m ≤ n ∧ 0 < d ∧ 0 < k ∧ 0 ≤ u ∧ Strict p ∧ 0 < ε ∧
    ε ≤ (1/24)^2/(1+576*s^2)^d ∧ 144 ≤ l ∧ 8 ≤ l*s^2*ε ∧
    (m:ℝ) ≤ n/4 ∧ (k:ℝ)^2*s^2 ≤ log n ∧ (m:ℝ)*p/k ≤ 1/100 ∧
    allowance s p u m d + (1/20 + spreadError n m l ε) ≤ 5/12 ∧ (1/230400)*F n s ≤ (m:ℝ)*d/8

theorem strongNumeric : ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
    0 < s → s ≤ 1/48 → T ≤ (n:ℝ)*s^2 → Strong n s := by
  obtain ⟨T,hT,H⟩ := large_cutoff
  refine ⟨T,hT,?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually (eventually_ge_atTop T),eventually_ge_atTop 20] with n hn hn20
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
  obtain ⟨l,ε,he0,small,hl,hscale,herr⟩ :=
    spread hy hs (by linarith) hmn ht hpow (H _ hnt).1
  exact ⟨m,d,k,l,p,u,ε,hm,hsz,hd,hk,hu,hp,he0,small,hl,hscale,hm4,hlg,hkp,
    by linarith only [hcost,herr],loss hy hd' hmn he hs⟩

#print axioms strongNumeric
end
end RangeProof

