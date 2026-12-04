import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! The finite capped support formula in Appendix F.8. -/
namespace Capped.Support
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]
noncomputable section

def Feasible (c : I → ℝ) (m : ℝ) (u : I → ℝ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ c i) ∧ ∑ i, u i = m

def dual (c f : I → ℝ) (m a : ℝ) : ℝ :=
  m*a + ∑ i, c i * max (f i - a) 0

omit [Nonempty I] in
theorem weak_duality {c f u : I → ℝ} {m : ℝ} (hu : Feasible c m u) (a : ℝ) :
    ∑ i, u i * f i ≤ dual c f m a := by
  have h (i : I) : u i * f i ≤ u i * a + c i * max (f i-a) 0 := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (f i-a) 0) (hu.1 i).1
    have h2 := mul_le_mul_of_nonneg_right (hu.1 i).2 (le_max_right (f i-a) 0)
    linarith
  simpa [dual, Finset.sum_add_distrib, ← Finset.sum_mul, hu.2] using
    Finset.sum_le_sum (fun i (_ : i ∈ univ) => h i)

private theorem quantile (c f : I → ℝ) (m : ℝ) (hm : 0 ≤ m) (ht : m ≤ ∑ i, c i) :
    ∃ k : I, (∑ i, if f k < f i then c i else 0) ≤ m ∧
      m ≤ ∑ i, if f k ≤ f i then c i else 0 := by
  classical
  let G := univ.filter (fun k : I => m ≤ ∑ i, if f k ≤ f i then c i else 0)
  obtain ⟨lo, _, hb⟩ := univ.exists_min_image f univ_nonempty
  have hlo : lo ∈ G := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa [fun i => hb i (mem_univ i)] using ht⟩
  obtain ⟨k, hk, hmax⟩ := G.exists_max_image f ⟨lo,hlo⟩
  refine ⟨k, ?_, (mem_filter.mp hk).2⟩
  by_contra! hgt
  let U := univ.filter (fun i : I => f k < f i)
  have hU : U.Nonempty := by
    by_contra he
    have hem (i : I) : ¬ f k < f i := fun hi =>
      he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [hem] at hgt
    linarith
  obtain ⟨t,htU,hmin⟩ := U.exists_min_image f hU
  have hkt := (mem_filter.mp htU).2
  have iff_ (i : I) : f t ≤ f i ↔ f k < f i :=
    ⟨lt_of_lt_of_le hkt, fun h => hmin i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have htG : t ∈ G :=
    mem_filter.mpr ⟨mem_univ _, by simpa only [iff_] using hgt.le⟩
  exact (not_lt_of_ge (hmax t htG)) hkt

/-- Primal and dual optimal values are attained by an explicit capped histogram
and a single threshold, even when the prescribed mass is zero. -/
theorem attained (c f : I → ℝ) (m : ℝ) (hc : ∀ i, 0 ≤ c i) (hm : 0 ≤ m)
    (ht : m ≤ ∑ i, c i) :
    ∃ (u : I → ℝ) (k : I), Feasible c m u ∧
      (∑ i, u i * f i) = dual c f m (f k) ∧
      (∀ v, Feasible c m v → ∑ i, v i * f i ≤ ∑ i, u i * f i) ∧
      (∀ b, dual c f m (f k) ≤ dual c f m b) := by
  classical
  obtain ⟨k,hlo,hhi⟩ := quantile c f m hm ht
  let a := f k
  let hi (i : I) : ℝ := if a < f i then c i else 0
  let eqw (i : I) : ℝ := if f i = a then c i else 0
  let H := ∑ i, hi i
  let E := ∑ i, eqw i
  have hH : H ≤ m := hlo
  have hHE : m ≤ H + E := by
    apply hhi.trans
    dsimp only [H, E]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases lt_trichotomy (f i) a with h | h | h
    · simp [a, hi, eqw, (show f i < f k from h).ne, (show f i < f k from h).not_ge, (show f i < f k from h).not_gt]
    · simp [hi, eqw, a, show f i = f k from h]
    · simp [hi, eqw, a, show f k < f i from h, (show f k < f i from h).le, (show f k < f i from h).ne']
  let w := (m-H)/E
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => by dsimp [eqw]; split <;> simp [hc]
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hH) hE
  have hw1 : w ≤ 1 := by
    by_cases h : E=0
    · simp [w,h]
    · apply (div_le_iff₀ (lt_of_le_of_ne hE (Ne.symm h))).mpr
      linarith
  have hwE : w * E = m-H := by
    by_cases h : E=0
    · rw [h]; simp; linarith
    · exact div_mul_cancel₀ _ h
  let u (i : I) := hi i + w*eqw i
  have hbound (i : I) : 0 ≤ u i ∧ u i ≤ c i := by
    rcases lt_trichotomy (f i) a with h | h | h
    · simp [u,hi,eqw,h.ne,h.not_gt,hc]
    · simpa [u,hi,eqw,h] using And.intro (mul_nonneg hw (hc i))
        (show w*c i ≤ c i by simpa using mul_le_mul_of_nonneg_right hw1 (hc i))
    · simp [u,hi,eqw,h,h.ne',hc]
  have hsum : ∑ i, u i = m := by
    change (∑ i, (hi i + w*eqw i)) = m
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change H + w*E = m
    linarith
  have hu : Feasible c m u := ⟨hbound,hsum⟩
  have heq : (∑ i, u i * f i) = dual c f m a := by
    unfold dual
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (f i) a with h | h | h
    · simp [u,hi,eqw,h.ne,h.not_gt,max_eq_right (sub_nonpos.mpr h.le)]
    · simp [h]
    · simp [u,hi,eqw,h,h.ne',max_eq_left (sub_nonneg.mpr h.le)]
      ring
  refine ⟨u,k,hu,heq,?_,?_⟩
  · intro v hv
    rw [heq]
    exact weak_duality hv a
  · intro b
    change dual c f m a ≤ _
    rw [← heq]
    exact weak_duality hu b

/-- F.8 in the paper's variables. A single scalar is simultaneously the
maximum over feasible masses and the minimum over thresholds in [-1,1]. -/
theorem paper_identity (μ f : I → ℝ) (D m : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hnorm : ∑ i, μ i = 1) (hD : 1 ≤ D) (hm : m ∈ Set.Icc 0 1)
    (hf : ∀ i, f i ∈ Set.Icc (-1) 1) :
    ∃ z : ℝ,
      IsGreatest {v : ℝ | ∃ u : I → ℝ, Feasible (fun i => D*μ i) m u ∧
        (∑ i, u i*f i) = v} z ∧
      IsLeast {v : ℝ | ∃ a ∈ Set.Icc (-1 : ℝ) 1,
        m*a+D*(∑ i, μ i*max (f i-a) 0) = v} z := by
  let c := fun i => D*μ i
  have htotal : ∑ i, c i = D := by simp [c, ← Finset.mul_sum, hnorm]
  obtain ⟨u,k,hu,heq,hmx,hmn⟩ := attained c f m
    (fun i => mul_nonneg (by linarith) (hμ i)) hm.1 (htotal ▸ hm.2.trans hD)
  have to_dual (a : ℝ) : dual c f m a = m*a+D*(∑ i, μ i*max (f i-a) 0) := by
    simp [dual,c,Finset.mul_sum,mul_assoc]
  refine ⟨∑ i, u i*f i, ⟨⟨u,hu,rfl⟩, ?_⟩, ⟨⟨f k,hf k, (to_dual _).symm.trans heq.symm⟩, ?_⟩⟩
  · rintro v ⟨s,hs,rfl⟩
    exact hmx s hs
  · rintro v ⟨a,_,rfl⟩
    exact heq.le.trans ((hmn a).trans (to_dual a).le)

#print axioms paper_identity

end
end Capped.Support
