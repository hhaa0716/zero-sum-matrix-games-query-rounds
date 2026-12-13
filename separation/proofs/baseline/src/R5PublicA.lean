import R5PublicUpper
import R5PublicLower

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

/-- The advice (partition, indicator rows and value) is fixed before
the world is drawn. The estimate holds for any eligible K. -/
theorem advice {s0 : ℝ} (hK : 0<K) (hu : 1/(K:ℝ)+s0<1/2)
    (ha : 0 ≤ a) (ha1 : a<1) (hs : 0<s) (hs0 : s ≤ s0) :
    let b := Unified.opt (Feasible.{0} hK a s)
    IsLeast {R | Feasible.{0} hK a s R} b ∧
    1/(24*K*√(s*max a s)) < (b:ℝ) ∧ (b:ℝ) ≤ 2322/√(s*max a s) := by
  have hK2 : 2 ≤ K := by
    by_contra! e
    have u : K=1 := by omega
    rw [u,Nat.cast_one,div_one] at hu
    linarith
  have h1 : s<1 := by linarith [show 0≤1/(K:ℝ) by positivity]
  obtain ⟨R,b,run⟩ := Unified.curveUpper .binary .gap ha ha1 hs h1
  obtain ⟨least,hi⟩ := Unified.attain (M:=Feasible.{0} hK a s) (ignore hK run)
  exact ⟨least,public_lower hK2 hu ha1 hs hs0 least.1,(Nat.cast_le.mpr hi).trans b⟩

def eligible (s0 : ℝ) (K : ℕ) := 0<K ∧ Even K ∧ 1/(K:ℝ)+s0<1/2

theorem choose_even {s0 : ℝ} (h0 : s0 < 1/2) :
    ∃ K, IsLeast {K | eligible s0 K} K := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(1/2-s0))
  have mp : 0<(m:ℝ) := lt_trans (div_pos zero_lt_one (by linarith)) hm
  have m0 : 0 < m := by exact_mod_cast mp
  have e : eligible s0 (2*m) := by
    refine ⟨by omega,even_two_mul _,?_⟩
    have u : 1/(1/2-s0)<((2*m:ℕ):ℝ) := by push_cast;linarith
    rw [div_lt_iff₀ (by linarith)] at u
    rw [←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    simpa only [mul_comm] using u
  have h : ∃ K, eligible s0 K := ⟨_,e⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ k => Nat.find_min' h k⟩

theorem theoremA_public {s0 : ℝ} (_h0 : 0<s0) (h1 : s0<1/2) :
    ∃ K, IsLeast {K | eligible s0 K} K ∧
      ∃ hK : 0<K, ∀ a s : ℝ, 0≤a → a<1 → 0<s → s ≤ s0 →
        let b := Unified.opt (Feasible.{0} hK a s)
        IsLeast {R | Feasible.{0} hK a s R} b ∧
        1/(24*K*√(s*max a s)) < (b:ℝ) ∧ (b:ℝ) ≤ 2322/√(s*max a s) := by
  obtain ⟨K,least⟩ := choose_even h1
  exact ⟨K,least,least.1.1,fun _ _ => advice least.1.1 least.1.2.2⟩

#print axioms advice
#print axioms theoremA_public
end
end PublicRounds

