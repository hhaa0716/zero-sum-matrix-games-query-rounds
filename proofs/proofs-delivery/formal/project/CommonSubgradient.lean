import DenseCenters
import GameAlternative

/-! A single subgradient of the hinge-sum potential supports its constrained
minimum in every feasible direction at once. The feasible set need only be
convex. Compactness enters on the finite product of allowable slopes. -/
namespace Paper01.Upper.CommonSubgradient

open Finset Set Paper01.GameAlternative
open scoped BigOperators
noncomputable section

variable {J H : Type*} [Fintype J] [Fintype H]

def lowerSlope (p θ : ℝ) : ℝ := if θ < p then 1 else 0
def upperSlope (p θ : ℝ) : ℝ := if θ ≤ p then 1 else 0
def Box (p : J → ℝ) (θ : H → ℝ) : Set (J × H → ℝ) :=
  Icc (fun i => lowerSlope (p i.1) (θ i.2)) (fun i => upperSlope (p i.1) (θ i.2))

def sumH (θ : H → ℝ) (p : J → ℝ) : ℝ := ∑ j, ∑ h, max (p j - θ h) 0
def aggregate (g : J × H → ℝ) (j : J) : ℝ := ∑ h, g (j,h)
def loss (p : J → ℝ) (g : J × H → ℝ) (q : J → ℝ) : ℝ :=
  dot (fun i : J × H => p i.1 - q i.1) g

theorem loss_eq (p : J → ℝ) (g : J × H → ℝ) (q : J → ℝ) :
    loss p g q = dot (aggregate g) p - dot (aggregate g) q := by
  simp only [loss, dot_apply, aggregate, Fintype.sum_prod_type, Finset.sum_mul,
    ←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro h _
  ring

theorem scalar_support (p x θ c : ℝ)
    (hc : c ∈ Icc (lowerSlope p θ) (upperSlope p θ)) :
    max (p-θ) 0 + c*(x-p) ≤ max (x-θ) 0 := by
  rcases lt_trichotomy p θ with h | h | h
  · have he : c = 0 := by
      simpa [lowerSlope, upperSlope, h.not_gt, h.not_ge] using hc
    simp [he, max_eq_right (sub_nonpos.mpr h.le)]
  · subst p
    have hc' : c ∈ Icc (0:ℝ) 1 := by simpa [lowerSlope,upperSlope] using hc
    rw [sub_self, max_self, zero_add]
    by_cases hd : 0 ≤ x - θ
    · rw [max_eq_left hd]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc'.2 hd
    · exact (mul_nonpos_of_nonneg_of_nonpos hc'.1 (le_of_not_ge hd)).trans (le_max_right _ _)
  · have he : c = 1 := by
      simpa [lowerSlope,upperSlope,h,h.le] using hc
    rw [he, one_mul, max_eq_left (sub_nonneg.mpr h.le)]
    linarith [le_max_left (x-θ) 0]

theorem sum_support (p x : J → ℝ) (θ : H → ℝ) {g : J × H → ℝ} (hg : g ∈ Box p θ) :
    sumH θ p + (∑ j, aggregate g j*(x j-p j)) ≤ sumH θ x := by
  unfold sumH aggregate
  simp only [Finset.sum_mul, ←Finset.sum_add_distrib]
  exact sum_le_sum (fun j _ => sum_le_sum (fun h _ =>
    scalar_support _ _ _ _ ⟨hg.1 (j,h),hg.2 (j,h)⟩))

def directionSlope (p q θ : ℝ) : ℝ :=
  if θ < p then 1 else if p = θ ∧ p ≤ q then 1 else 0

theorem direction_coeff (p q θ : ℝ) :
    directionSlope p q θ ∈ Icc (lowerSlope p θ) (upperSlope p θ) ∧
    directionSlope p q θ * (q-p) = hingeSlope p q θ := by
  rcases lt_trichotomy p θ with h | h | h
  · simp [directionSlope, lowerSlope, upperSlope, hingeSlope, h.not_gt, h.ne, h.not_ge]
  · subst θ
    by_cases hq : p ≤ q
    · simp [directionSlope, lowerSlope, upperSlope, hingeSlope, hq]
    · simp [directionSlope, lowerSlope, upperSlope, hingeSlope, hq,
        max_eq_right (sub_nonpos.mpr (not_le.mp hq).le)]
  · simp [directionSlope, lowerSlope, upperSlope, hingeSlope, h, h.le]

theorem one_direction (K : Set (J → ℝ)) (hK : Convex ℝ K) (p q : J → ℝ) (hp : p∈K) (hq : q∈K)
    (θ : H → ℝ) (hmin : ∀ z ∈ K, sumH θ p ≤ sumH θ z) :
    ∃ g ∈ Box p θ, loss p g q ≤ 0 := by
  let g := fun i : J×H => directionSlope (p i.1) (q i.1) (θ i.2)
  have hc (i : J × H) := direction_coeff (p i.1) (q i.1) (θ i.2)
  refine ⟨g, ⟨fun i => (hc i).1.1, fun i => (hc i).1.2⟩, ?_⟩
  have hd := hingeSlope_nonneg_of_min (fun i : J×H => p i.1) (fun i : J×H => q i.1)
    (fun i : J×H => θ i.2) (by
      intro t ht ht'
      have hseg := hK hp hq (show 0 ≤ 1-t by linarith) ht (show (1-t)+t=1 by ring)
      have eq : (1-t) • p + t • q = (fun j => p j + t*(q j-p j)) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [eq] at hseg
      simpa only [Fintype.sum_prod_type, sumH] using hmin _ hseg)
  have he : loss p g q = -(∑ i : J×H, hingeSlope (p i.1) (q i.1) (θ i.2)) := by
    rw [loss,dot_apply, ←Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←(hc i).2]
    unfold g
    ring
  rw [he]
  linarith

theorem common_slope (K : Set (J → ℝ)) (hK : Convex ℝ K) (p : J → ℝ) (hp : p∈K)
    (θ : H → ℝ) (hmin : ∀ z ∈ K, sumH θ p ≤ sumH θ z) :
    ∃ g ∈ Box p θ,
      (∀ x : J → ℝ, sumH θ p + (∑ j, aggregate g j*(x j-p j)) ≤ sumH θ x) ∧
      ∀ q ∈ K, 0 ≤ ∑ j, aggregate g j*(q j-p j) := by
  classical
  let X := Box p θ
  have hX : X.Nonempty := by obtain ⟨g,hg,_⟩ := one_direction K hK p p hp hp θ hmin; exact ⟨g,hg⟩
  have compactX : IsCompact X := isCompact_Icc
  have convexX : Convex ℝ X := convex_Icc _ _
  have continuousG (q : J → ℝ) : Continuous (fun g : J×H→ℝ => loss p g q) :=
    (dot _).continuous_on_pi
  have convexG (q : J → ℝ) : QuasiconvexOn ℝ X (fun g : J×H→ℝ => loss p g q) :=
    ((dot _).convexOn convexX).quasiconvexOn
  have continuousQ (g : J×H → ℝ) : Continuous (loss p g) := by
    simp_rw [show loss p g = fun q => dot (aggregate g) p - dot (aggregate g) q by
      funext q; exact loss_eq p g q]
    exact continuous_const.sub (dot _).continuous_on_pi
  have concaveQ (g : J×H → ℝ) : QuasiconcaveOn ℝ K (loss p g) := by
    rw [show loss p g = fun q => dot (aggregate g) p - dot (aggregate g) q by
      funext q; exact loss_eq p g q]
    exact ((concaveOn_const _ hK).sub ((dot _).convexOn hK)).quasiconcaveOn
  have hex : ∃ g ∈ X, ∀ q ∈ K, loss p g q ≤ 0 := by
    by_contra! h
    let U (q : K) := {g : J×H→ℝ | 0 < loss p g q.val}
    have cover : X ⊆ ⋃ q : K, U q := by
      intro g hg
      obtain ⟨q,hq,hw⟩ := h g hg
      exact mem_iUnion.mpr ⟨⟨q,hq⟩,hw⟩
    obtain ⟨t, hcover⟩ := compactX.elim_finite_subcover U
      (fun q => isOpen_lt continuous_const (continuousG q.val)) cover
    let s := Subtype.val '' (t : Set K)
    have finiteS : s.Finite := t.finite_toSet.image _
    have subK : s ⊆ K := by rintro x ⟨y,_,rfl⟩; exact y.property
    have fail : ∀ g ∈ X, ∃ q ∈ s, 0 < loss p g q := by
      intro g hg
      obtain ⟨q,hq⟩ := mem_iUnion.mp (hcover hg)
      obtain ⟨mem, hw⟩ := mem_iUnion.mp hq
      exact ⟨q.val,⟨q,mem,rfl⟩,hw⟩
    obtain ⟨q,hq,contra⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := loss p) hX compactX
      (fun q _ => (continuousG q).continuousOn.lowerSemicontinuousOn) (fun q _ => convexG q)
      hK (fun g _ => (continuousQ g).continuousOn.upperSemicontinuousOn) (fun g _ => concaveQ g)
      convexX finiteS subK fail
    obtain ⟨g,hg,hgq⟩ := one_direction K hK p q hp hq θ hmin
    exact (contra g hg).not_ge hgq
  obtain ⟨g,hg,has⟩ := hex
  refine ⟨g,hg,fun x => sum_support p x θ hg, ?_⟩
  intro q hq
  have h := has q hq
  rw [loss_eq, dot_apply, dot_apply] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

#print axioms common_slope

/-- The actual center and dyadic grid of §3, with a single globally
supporting subgradient that simultaneously points into every feasible
displacement. Each coordinate is the sum of admissible hinge slopes. -/
theorem selected_center_subgradient {I : Type*} (A : I → J → ℝ) (B : Finset I) (v : ℝ)
    (L : ℕ) (hne : (DensePotential.feasible A B v).Nonempty) :
    let p := DensePotential.selectCenter L (DensePotential.feasible A B v)
    let θ := fun h : Fin (L+1) => (2:ℝ)⁻¹ ^ (h:ℕ)
    ∃ c ∈ Box p θ,
      (∀ x : J → ℝ, DensePotential.potential L p + (∑ j, aggregate c j*(x j-p j))
        ≤ DensePotential.potential L x) ∧
      ∀ q ∈ DensePotential.feasible A B v, 0 ≤ ∑ j, aggregate c j*(q j-p j) := by
  dsimp only
  let K := DensePotential.feasible A B v
  let p := DensePotential.selectCenter L K
  let θ := fun h : Fin (L+1) => (2:ℝ)⁻¹ ^ (h:ℕ)
  have same (z : J → ℝ) : sumH θ z = DensePotential.potential L z := by
    simp only [sumH, DensePotential.potential, θ, ←Fin.sum_univ_eq_sum_range]
  have cv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have hz := DensePotential.feasible_segment hx hy hb hb1
    have eq : a • x + b • y = fun j => x j + b*(y j-x j) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show a = 1-b by linarith]
      ring
    exact eq ▸ hz
  obtain ⟨hp, hmin⟩ := DensePotential.selectCenter_spec A B L v hne
  obtain ⟨c,hc,hs,hd⟩ := common_slope K cv p hp θ (fun z hz => by simpa only [same] using hmin z hz)
  exact ⟨c,hc,fun x => by simpa only [same] using hs x,hd⟩

#print axioms selected_center_subgradient
end
end Paper01.Upper.CommonSubgradient
