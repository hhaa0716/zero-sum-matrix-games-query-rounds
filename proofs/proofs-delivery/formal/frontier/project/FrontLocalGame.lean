import FrontLocalSets
import GameAlternative

/-! Deterministic selection of a saddle point of the observed completed
matrix on the two local mass polytopes. -/
namespace Paper01.FrontLocalGame

open Set Finset
open FrontSurvivor FrontBlind
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

structure Result (M : I → J → ℝ) (Sr Lr : Set I) (Sc Lc : Set J) (bs bl : ℝ) where
  x : I → ℝ
  y : J → ℝ
  w : ℝ
  hx : Local Sr Lr bs bl x
  hy : Local Sc Lc bs bl y
  rowUpper : ∀ z, Local Sr Lr bs bl z → pay M z y ≤ w
  colLower : ∀ z, Local Sc Lc bs bl z → w ≤ pay M x z

private theorem pay_eq (M : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    GameAlternative.pay M y x = pay M x y := by
  simp only [GameAlternative.pay,GameAlternative.dot_apply,pay,Upper.DenseTransfer.dot,mul_comm]

/-- All arguments are known after the line-and-rectangle batch. -/
def solve (M : I → J → ℝ) (Sr Lr : Set I) (Sc Lc : Set J) (bs bl : ℝ)
    (hr : Sr.Nonempty) (hc : Sc.Nonempty) (hs : 0≤bs) (hl : 0≤bl) :
    Result M Sr Lr Sc Lc bs bl := Classical.choice (by
  let X := {x | Local Sr Lr bs bl x}
  let Y := {y | Local Sc Lc bs bl y}
  have xconv : Convex ℝ X := FrontLocalSets.convex_local Sr Lr bs bl
  have yconv : Convex ℝ Y := FrontLocalSets.convex_local Sc Lc bs bl
  have cont (x : I → ℝ) : Continuous (fun y => GameAlternative.pay M y x) := by
    simp only [GameAlternative.pay_swap]; apply LinearMap.continuous_on_pi
  have convex (x : I → ℝ) : QuasiconvexOn ℝ Y (fun y => GameAlternative.pay M y x) := by
    simp only [GameAlternative.pay_swap]
    exact ((GameAlternative.dot _).convexOn yconv).quasiconvexOn
  have cont' (y : J → ℝ) : Continuous (GameAlternative.pay M y) :=
    (GameAlternative.dot _).continuous_on_pi
  have concave (y : J → ℝ) : QuasiconcaveOn ℝ X (GameAlternative.pay M y) :=
    ((GameAlternative.dot _).concaveOn xconv).quasiconcaveOn
  obtain ⟨y,hy,x,hx,h⟩ := Sion.exists_isSaddlePointOn
    (FrontLocalSets.nonempty_local Sc Lc bs bl hc hs hl) yconv
    (FrontLocalSets.compact_local Sc Lc bs bl)
    (fun x _ => (cont x).continuousOn.lowerSemicontinuousOn) (fun x _ => convex x)
    xconv (FrontLocalSets.nonempty_local Sr Lr bs bl hr hs hl)
    (FrontLocalSets.compact_local Sr Lr bs bl)
    (fun y _ => (cont' y).continuousOn.upperSemicontinuousOn) (fun y _ => concave y)
  refine ⟨⟨x,y,pay M x y,hx,hy,?_,?_⟩⟩
  · intro z hz
    simpa only [pay_eq] using (h y hy z hz)
  · intro z hz
    simpa only [pay_eq] using (h z hz x hx))

def masked (M : I → J → ℝ) (Sr Lr : Set I) (Sc Lc : Set J) (i : I) (j : J) : ℝ :=
  open Classical in if visible Sr Sc Lr Lc i j then M i j else 0

omit [Fintype I] [Fintype J] in
theorem masked_eq_of_agree {A B : I → J → ℝ} {Sr Lr : Set I} {Sc Lc : Set J}
    (agree : ∀ i j, visible Sr Sc Lr Lc i j → A i j = B i j) :
    masked A Sr Lr Sc Lc = masked B Sr Lr Sc Lc := by
  funext i j
  simp only [masked]
  split <;> simp_all

omit [Fintype I] [Fintype J] in
theorem masked_range {A : I → J → ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (Sr Lr : Set I) (Sc Lc : Set J) : ∀ i j, masked A Sr Lr Sc Lc i j ∈ Set.Icc (0:ℝ) 1 := by
  intro i j
  unfold masked
  split
  · exact hA i j
  · norm_num

omit [Fintype I] [Fintype J] in
theorem masked_agrees (A : I → J → ℝ) (Sr Lr : Set I) (Sc Lc : Set J)
    (i : I) (j : J) (h : visible Sr Sc Lr Lc i j) :
    A i j = masked A Sr Lr Sc Lc i j := by simp [masked,h]

end
end Paper01.FrontLocalGame
