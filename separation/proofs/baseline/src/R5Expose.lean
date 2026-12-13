import R5Advance

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
variable [NeZero n] [NeZero z]
variable (C : Fin n → Fin r → Fin z) (ask : RuleB n)

def fail (p d : ℝ) (t k : ℕ) (j : Fin r) := avg (fun I W =>
  (law p (fake C I W j)).E (fun A => leaked p d k (zoneAt C I W j) (history ask t A)))

theorem hidden_charge (p d : ℝ) (t k : ℕ) (j : Fin r) :
    exposure C ask p t j ≤ fail C ask p d t k j + (z:ℝ)⁻¹*(limit p d k:ℝ) := by
  unfold exposure fail
  rw [←avg_const (r:=r) (n:=n) (z:=z) ((z:ℝ)⁻¹*(limit p d k:ℝ)),←avg_add]
  apply avg_digit j
  intro I W
  simp only [fake_digit]
  rw [←Law.sumE _ (fun a A => flag (touch (hidden C I (Function.update W j a) j) (history ask t A))),
    ←Law.smul,←Law.const (law p (fake C I W j)) ((z:ℝ)⁻¹*(limit p d k:ℝ)),←Law.add]
  apply Law.mono
  intro A
  let x := history ask t A
  let E := fun a => touch (hidden C I (Function.update W j a) j) x
  change (z:ℝ)⁻¹*(∑ a, flag (E a)) ≤ leaked p d k (zoneAt C I W j) x + _
  unfold leaked
  by_cases h : limit p d k < maskCount (zoneAt C I W j) (addresses x)
  · rw [flag_yes h]
    have a : ∑ a, flag (E a) ≤ (z:ℝ) := by
      have v (a) (_ : a ∈ univ) : flag (E a) ≤ 1 := by unfold flag;split <;> simp
      simpa using sum_le_sum v
    have nz : (z:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne z
    apply le_trans (mul_le_mul_of_nonneg_left a (by positivity : 0≤(z:ℝ)⁻¹))
    rw [inv_mul_cancel₀ nz]
    exact le_add_of_nonneg_right (by positivity)
  rw [flag_no h,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Nat.cast_le.mpr (le_of_not_gt h))
  apply digit_count (addresses x) (zoneAt C I W j) (fun c => C c.2 j) E
  intro a ha
  obtain ⟨c,hc,e⟩ := ha
  exact ⟨c,hc,(hidden_digit C I W j a c).mp e⟩

theorem avg_count (p : ℝ) (t : ℕ) (j : Fin r) :
    avg (fun I W => (law p (past C I W j.val)).E (fun A =>
      (count (I j) (addresses (history ask t A)):ℝ))) ≤
    (n:ℝ)⁻¹ * useCost ask p (fun I W => past C I W j.val) t := by
  unfold useCost
  rw [family_E,←avg_mul]
  apply avg_row j
  intro I W
  simp only [past_row C I W j le_rfl,Function.update_self]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←Law.sumE _ (fun i A => (count i (addresses (history ask t A)):ℝ))]
  simp only [←Nat.cast_sum,count_sum,Reads,le_refl]

theorem expose (hp : 0<p) (hu : p≤1) (hd : 0<d) (t k : ℕ) (j : Fin r) :
    exposure C ask p (t+k) j ≤ risk C ask p t j +
    d⁻¹*((n:ℝ)⁻¹*useCost ask p (fun I W => past C I W j.val) (t+k)) +
    (z:ℝ)⁻¹*(limit p d k:ℝ) := by
  apply le_trans (hidden_charge C ask p d (t+k) k j)
  refine add_le_add ?_ le_rfl
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_count C ask p (t+k) j)
    (by positivity : 0≤d⁻¹)))
  unfold fail risk
  rw [←avg_mul,←avg_add]
  apply avg_le
  intro I W
  rw [←Law.smul]
  exact zone hp hu hd _ _ (zoneAt C I W j) (I j) (fun _ => Or.inl)
    (fun _ h f => h.resolve_left f) (fun _ h => h.1) ask t k

#print axioms hidden_charge
#print axioms avg_count
#print axioms expose
end
end RoundBudget

