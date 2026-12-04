import RationalLP

/-! A single finite set of rational feasible points tests every real linear
objective on a nonempty compact rational polyhedron. We choose one point for
each attained set of tight inequalities. -/
namespace Paper01.RationalFaceTest
open Finset RationalLP
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem step_exists {K : Type*} (S : Finset K) (f : K → ℝ)
    (pos : ∀ i ∈ S, 0 < f i) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨t,ht,h⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    exact ⟨min (f i) t, lt_min (pos i (mem_insert_self ..)) ht,
      fun j hj => (mem_insert.mp hj).elim (fun e => e ▸ min_le_left ..)
        (fun hj => (min_le_right ..).trans (h j hj))⟩

private theorem extrapolate (w x y : J → ℝ) (t : ℝ) :
    (∑ j, w j * (x j + t*(x j-y j))) =
      (∑ j, w j*x j) + t*((∑ j, w j*x j) - (∑ j, w j*y j)) := by
  rw [←sum_sub_distrib, mul_sum, ←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem optimum_on_face (A : I → J → ℚ) (b : I → ℚ) (x z w : J → ℝ)
    (hx : ∀ i, 0 ≤ slack A b x i)
    (face : ∀ i, slack A b x i = 0 → slack A b z i = 0)
    (hmin : ∀ p : J → ℝ, (∀ i, 0 ≤ slack A b p i) →
      (∑ j, w j*x j) ≤ ∑ j, w j*p j) :
    (∑ j, w j*z j) ≤ ∑ j, w j*x j := by
  classical
  let g := slack A b x
  let h := slack A b z
  let bad := univ.filter fun i => g i < h i
  have pos (i) (hi : i ∈ bad) : 0 < g i := by
    have gt := (mem_filter.mp hi).2
    by_contra! hle
    have ee : g i = 0 := le_antisymm hle (hx i)
    have ez : h i = 0 := face i ee
    linarith
  obtain ⟨t,ht,htb⟩ := step_exists bad (fun i => g i/(h i - g i))
    (fun i hi => div_pos (pos i hi) (sub_pos.mpr (mem_filter.mp hi).2))
  let next (j : J) := x j + t*(x j-z j)
  have hh (i) : 0 ≤ slack A b next i := by
    have exp : slack A b next i = g i + t*(g i-h i) := by
      unfold g h slack next
      rw [extrapolate]
      ring
    rw [exp]
    by_cases hi : i ∈ bad
    · have := (le_div_iff₀ (sub_pos.mpr (mem_filter.mp hi).2)).mp (htb i hi)
      linarith only [this]
    · have diff : h i ≤ g i := by simpa [bad] using hi
      exact add_nonneg (hx i) (mul_nonneg ht.le (sub_nonneg.mpr diff))
  have bound := hmin next hh
  rw [show (∑ j, w j * next j) = _ from extrapolate w x z t] at bound
  by_contra! le
  linarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr le)]

theorem finite_tests (A : I → J → ℚ) (b : I → ℚ) (Y : Set (J → ℝ))
    (model : ∀ z, z ∈ Y ↔ ∀ i, 0 ≤ slack A b z i)
    (compact : IsCompact Y) (ne : Y.Nonempty) :
    ∃ F : Finset (J → ℚ), F.Nonempty ∧
      (∀ q ∈ F, (fun j => (q j : ℝ)) ∈ Y) ∧
      ∀ (w z : J → ℝ), z ∈ Y → ∃ q ∈ F, (∑ j, w j*(q j : ℝ)) ≤ ∑ j, w j*z j := by
  classical
  let face (p : J → ℝ) := univ.filter fun i => slack A b p i = 0
  let castQ (q : J → ℚ) (j : J) : ℝ := q j
  let Good (S : Finset I) := ∃ q : J → ℚ, castQ q ∈ Y ∧ face (castQ q) = S
  let U := {S : Finset I // Good S}
  let rep (S : U) := Classical.choose S.property
  have spec (S : U) : castQ (rep S) ∈ Y ∧ face (castQ (rep S)) = S.val :=
    Classical.choose_spec S.property
  have realized (p : J → ℝ) (hp : p ∈ Y) : Good (face p) := by
    obtain ⟨q,hq⟩ := rational_same_face A b p ((model p).mp hp)
    refine ⟨q,(model _).mpr (fun i => (hq i).1),?_⟩
    ext i
    simpa [face,castQ] using (hq i).2
  let F := univ.image rep
  have member (S : U) : rep S ∈ F := mem_image_of_mem _ (mem_univ S)
  obtain ⟨p₀,h₀⟩ := ne
  let S₀ : U := ⟨face p₀,realized p₀ h₀⟩
  refine ⟨F,⟨rep S₀,member S₀⟩,?_,?_⟩
  · intro q hq
    obtain ⟨S,_,rfl⟩ := mem_image.mp hq
    exact (spec S).1
  · intro w z hz
    have cont : Continuous (fun p : J → ℝ => ∑ j, w j*p j) := by fun_prop
    obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨p₀,h₀⟩ cont.continuousOn
    let S : U := ⟨face x,realized x hx⟩
    refine ⟨rep S,member S,le_trans ?_ (hmin hz)⟩
    apply optimum_on_face A b x (castQ (rep S)) w ((model x).mp hx) _ (fun p hp => hmin ((model p).mpr hp))
    intro i hi
    have mem : i ∈ face (castQ (rep S)) := by
      rw [(spec S).2]
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
    exact (mem_filter.mp mem).2

#print axioms finite_tests
end Paper01.RationalFaceTest
