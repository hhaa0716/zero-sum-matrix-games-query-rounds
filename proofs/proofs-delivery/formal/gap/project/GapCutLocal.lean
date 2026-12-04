import GapCut
import FrontLocalGame

/-! Local saddle points for a finite family of cumulative tail constraints.
Their computation uses only the supplied surrogate matrix and sampled sets. -/
namespace Paper01.GapCutLocal
open Set Finset FrontCover FrontBlind FrontSurvivor
open scoped Classical
noncomputable section

variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J] {H : ℕ}

def poly (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ) : Set (K → ℝ) :=
  {x | x ∈ stdSimplex ℝ K ∧ ∀ k, outside x (P k) ≤ b k}

private def massMap (S : Set K) : (K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ univ.filter (fun j => j ∉ S), LinearMap.proj j

private theorem massMap_apply (S : Set K) (x : K → ℝ) :
    massMap S x = outside x S := by simp [massMap,outside,LinearMap.sum_apply]

private theorem poly_eq (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ) :
    poly P b = stdSimplex ℝ K ∩ ⋂ i, {x | massMap (P i) x ≤ b i} := by
  ext x
  simp [poly, massMap_apply]

theorem convex_poly (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ) :
    Convex ℝ (poly P b) := by
  rw [poly_eq]
  exact (convex_stdSimplex ℝ K).inter (convex_iInter (fun k =>
    convex_halfSpace_le (massMap (P k)).isLinear (b k)))

theorem compact_poly (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ) :
    IsCompact (poly P b) := by
  rw [poly_eq]
  exact (isCompact_stdSimplex ℝ K).inter_right (isClosed_iInter (fun k =>
    isClosed_le (massMap (P k)).continuous_on_pi continuous_const))

theorem nonempty_poly (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ)
    (mon : Monotone P) (hn : (P 0).Nonempty) (hb : ∀ k, 0 ≤ b k) : (poly P b).Nonempty := by
  obtain ⟨j,hj⟩ := hn
  refine ⟨Pi.single j 1,single_mem_stdSimplex ℝ j,?_⟩
  intro k
  have inj : j ∈ P k := mon (Fin.zero_le k) hj
  have eq : outside (Pi.single j (1 : ℝ)) (P k) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i ≠ j := fun e => (mem_filter.mp hi).2 (e ▸ inj)
    simp [ne]
  exact eq.le.trans (hb k)

theorem outer (P : Fin (H+1) → Set K) (b : Fin (H+1) → ℝ)
    (mon : Monotone P) {z : K → ℝ} (hz : z ∈ poly P b) :
    Local (P 0) (P (Fin.last H)) (b 0) (b (Fin.last H)) z := by
  refine ⟨hz.1, hz.2 0, ?_⟩
  rw [Set.union_eq_right.mpr (mon (Fin.zero_le (Fin.last H)))]
  exact hz.2 _

structure Result (M : I → J → ℝ) (pr : Fin (H+1) → Set I)
    (pc : Fin (H+1) → Set J) (b : Fin (H+1) → ℝ) where
  x : I → ℝ
  y : J → ℝ
  w : ℝ
  hx : x ∈ poly pr b
  hy : y ∈ poly pc b
  rowUpper : ∀ z ∈ poly pr b, pay M z y ≤ w
  colLower : ∀ z ∈ poly pc b, w ≤ pay M x z

private theorem pay_eq (M : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    GameAlternative.pay M y x = pay M x y := by
  simp only [GameAlternative.pay,GameAlternative.dot_apply,pay,Upper.DenseTransfer.dot,mul_comm]

def solve (M : I → J → ℝ) (pr : Fin (H+1) → Set I) (pc : Fin (H+1) → Set J)
    (b : Fin (H+1) → ℝ) (monR : Monotone pr) (monC : Monotone pc)
    (nr : (pr 0).Nonempty) (nc : (pc 0).Nonempty) (nb : ∀ i, 0 ≤ b i) :
    Result M pr pc b := Classical.choice (by
  let X := poly pr b
  let Y := poly pc b
  have cvx := convex_poly pr b
  have cvy := convex_poly pc b
  have cont (x : I → ℝ) : Continuous (fun y => GameAlternative.pay M y x) := by
    simp only [GameAlternative.pay_swap]; apply LinearMap.continuous_on_pi
  have convex (x : I → ℝ) : QuasiconvexOn ℝ Y (fun y => GameAlternative.pay M y x) := by
    simp only [GameAlternative.pay_swap]
    exact ((GameAlternative.dot _).convexOn cvy).quasiconvexOn
  have cont' (y : J → ℝ) : Continuous (GameAlternative.pay M y) :=
    (GameAlternative.dot _).continuous_on_pi
  have concave (y : J → ℝ) : QuasiconcaveOn ℝ X (GameAlternative.pay M y) :=
    ((GameAlternative.dot _).concaveOn cvx).quasiconcaveOn
  obtain ⟨y,hy,x,hx,h⟩ := Sion.exists_isSaddlePointOn
    (nonempty_poly pc b monC nc nb) cvy (compact_poly pc b)
    (fun x _ => (cont x).continuousOn.lowerSemicontinuousOn) (fun x _ => convex x)
    cvx (nonempty_poly pr b monR nr nb) (compact_poly pr b)
    (fun y _ => (cont' y).continuousOn.upperSemicontinuousOn) (fun y _ => concave y)
  refine ⟨⟨x,y,pay M x y,hx,hy,?_,?_⟩⟩
  · intro z hz
    simpa only [pay_eq] using (h y hy z hz)
  · intro z hz
    simpa only [pay_eq] using (h z hz x hx))

/-- The proof-stage record for any bounded completion agreeing with the
true table on the cells visible to the solver. The saddle itself sees `M`. -/
def stage (A M : I → J → ℝ) (pr : Fin (H+1) → Set I) (pc : Fin (H+1) → Set J)
    (b : Fin (H+1) → ℝ) (monR : Monotone pr) (monC : Monotone pc)
    (nr : (pr 0).Nonempty) (nc : (pc 0).Nonempty) (nb : ∀ i, 0 ≤ b i)
    (rangeM : ∀ i j, M i j ∈ Set.Icc 0 1)
    (seen : ∀ i j, visible (pr 0) (pc 0) (pr (Fin.last H)) (pc (Fin.last H)) i j →
      A i j = M i j) : GapCut.Stage A (b 0) (b (Fin.last H)) :=
  let w := solve M pr pc b monR monC nr nc nb
  ⟨M, pr 0, pr (Fin.last H), pc 0, pc (Fin.last H), rangeM, seen,
    poly pr b, poly pc b, fun _ => outer pr b monR, fun _ => outer pc b monC,
    w.x,w.y,w.w,w.hx,w.hy,w.rowUpper,w.colLower⟩

#print axioms solve
#print axioms stage
end
end Paper01.GapCutLocal
