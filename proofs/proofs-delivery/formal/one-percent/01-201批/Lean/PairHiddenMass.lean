import PairBase
import NearSamplingRows

/-! Counting a hidden subset of an exposed class. Swapping two ranks below
the class size leaves the simulated strategy unchanged. Hence all class
ranks contribute equally when summed over the full, uniformly sampled
world space, even when the strategy depends on every exposed answer. -/
namespace Paper01.PairHiddenMass
open Finset PairBase
open scoped Classical
noncomputable section

variable {n d : ℕ}

private def rankSwap (a b : Fin n) : Equiv.Perm (World n d) where
  toFun z := ((z.1.1,(Equiv.swap a b).trans z.1.2),z.2)
  invFun z := ((z.1.1,(Equiv.swap a b).trans z.1.2),z.2)
  left_inv := by
    rintro ⟨⟨w,e⟩,z⟩
    apply congrArg (fun p : Equiv.Perm (Fin n) => ((w,p),z))
    ext i
    simp
  right_inv := by
    rintro ⟨⟨w,e⟩,z⟩
    apply congrArg (fun p : Equiv.Perm (Fin n) => ((w,p),z))
    ext i
    simp

private theorem low_stable (a b : Fin n) (m : ℕ) (ha : a.val < m)
    (hb : b.val < m) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (((Equiv.swap a b).trans e).symm i).val<m ↔ (e.symm i).val<m := by
  change ((Equiv.swap a b) (e.symm i)).val < m ↔ (e.symm i).val < m
  by_cases ha' : e.symm i = a
  · simp [ha',ha,hb]
  by_cases hb' : e.symm i = b
  · simp [hb',ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne ha' hb']

private theorem sum_low (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (h : ℕ) :
    ∑ i ∈ low e h, x i = ∑ a ∈ NearSamplingRows.«prefix» n h, x (e a) := by
  let S := NearSamplingRows.«prefix» n h
  have eq : low e h = S.image e := by
    ext i
    constructor
    · intro hi
      exact mem_image.mpr ⟨e.symm i, (NearSamplingRows.mem_prefix _).2 ((mem_low ..).1 hi),
        e.apply_symm_apply i⟩
    · intro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      simpa using (NearSamplingRows.mem_prefix _).1 ha
  rw [eq,sum_image (fun a _ b _ h => e.injective h)]

theorem mass_tail (g m : ℕ) (hgm : g≤m) (hmn : m≤n) (hm : 0<m)
    (x : World n d → Fin n → ℝ) (nonneg : ∀ z i, 0 ≤ x z i)
    (total : ∀ z, ∑ i, x z i = 1)
    (stable : ∀ (w : NearSimulation.World n) (e e' : Equiv.Perm (Fin n)) (z : Noise n d),
      (∀ i, (e.symm i).val<m ↔ (e'.symm i).val<m) →
        x ((w,e),z) = x ((w,e'),z))
    (c : ℝ) (hc : 0<c) :
    ((univ.filter (fun z : World n d => c ≤ ∑ i ∈ G g z.1, x z i)).card : ℝ)
      ≤ (g:ℝ) / ((m:ℝ)*c) * Fintype.card (World n d) := by
  classical
  let V (a : Fin n) := ∑ z : World n d, x z (z.1.2 a)
  let z0 : Fin n := ⟨0,hm.trans_le hmn⟩
  have same (a : Fin n) (ha : a.val < m) : V a = V z0 := by
    change (∑ z : World n d, x z (z.1.2 a)) = _
    rw [← Equiv.sum_comp (rankSwap a z0) (fun z : World n d => x z (z.1.2 a))]
    apply sum_congr rfl
    intro z _
    rcases z with ⟨⟨w,e⟩,bits⟩
    change x ((w,(Equiv.swap a z0).trans e),bits) (e (Equiv.swap a z0 a)) =
      x ((w,e),bits) (e z0)
    rw [stable w _ e bits (low_stable a z0 m ha hm e), Equiv.swap_apply_left]
  have all (h : ℕ) (hh : h≤m) :
      (∑ z : World n d, ∑ i ∈ G h z.1, x z i) = (h:ℝ)*V z0 := by
    simp_rw [G,sum_low]
    rw [sum_comm]
    change (∑ a ∈ NearSamplingRows.«prefix» n h, V a) = _
    calc _ = ∑ _a ∈ NearSamplingRows.«prefix» n h, V z0 :=
              sum_congr rfl (fun a ha => same a (((NearSamplingRows.mem_prefix _).1 ha).trans_le hh))
         _ = _ := by simp [NearSamplingRows.prefix_card (hh.trans hmn)]
  have class_bound : (m:ℝ)*V z0 ≤ Fintype.card (World n d) := by
    rw [← all m le_rfl]
    calc _ ≤ ∑ _z : World n d, (1:ℝ) := sum_le_sum (fun z _ => by
              rw [← total z]
              exact sum_le_univ_sum_of_nonneg (fun i => nonneg z i))
         _ = _ := by simp
  let heavy := univ.filter (fun z : World n d => c ≤ ∑ i ∈ G g z.1, x z i)
  have marked : (heavy.card : ℝ)*c ≤ (g:ℝ)*V z0 := by
    rw [← all g hgm]
    calc _ = ∑ _z ∈ heavy, c := by simp
         _ ≤ ∑ z ∈ heavy, ∑ i ∈ G g z.1, x z i :=
              sum_le_sum fun z hz => (mem_filter.mp hz).2
         _ ≤ _ := sum_le_univ_sum_of_nonneg (fun z => sum_nonneg (fun i _ => nonneg z i))
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hscaled := mul_le_mul_of_nonneg_left class_bound (Nat.cast_nonneg (α:=ℝ) g)
  have hmass := mul_le_mul_of_nonneg_left marked hm'.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hm' hc)]
  change (heavy.card:ℝ)*(m*c) ≤ _
  nlinarith only [hscaled,hmass]

#print axioms mass_tail
end
end Paper01.PairHiddenMass
