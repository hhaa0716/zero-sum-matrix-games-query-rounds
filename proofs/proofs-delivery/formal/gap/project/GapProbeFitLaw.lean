import GapProbeMarginal
import GapRadRadius
import GapRadPush
import GapExecSolver

/-! The same physical cover event controls both the selected, data-dependent
local saddle moves and the conditional filtration of the two-batch rule. -/
namespace Paper01.GapProbeFitLaw
open Finset BinaryReduction.FrontTwoBatch FrontHistLocal GapProbeMarginal
open Upper.IntervalSolver Upper.DenseTransfer
open scoped Classical
noncomputable section
variable {n d l H : ℕ} [NeZero n]
variable {ns : Fin (H+1) → ℕ}

def opponents (tier : Fin l → Fin H) (b : Fin (H+1) → ℝ) (o : Side n d l) :=
  GapCutLocal.poly (GapExecSolver.cumulative tier o.1 o.2) b

def sideOK (tier : Fin l → Fin H) (b D δ : Fin (H+1) → ℝ)
    (A : Fin n → Fin n → ℝ) (p : Mix (Fin n)) (i : Fin (H+1))
    (z : Fin (ns i) → Fin n) (o : Side n d l) : Prop :=
  GapRad.Fits (fun (v : opponents tier b o) j => ∑ a, v.val a * A a j)
    (fun j => D i * p.val j) (δ i) z

def Covered (tier : Fin l → Fin H) (b D δ : Fin (H+1) → ℝ)
    (picks : ∀ i, Pick d l (ns i)) (A : Fin n → Fin n → ℝ)
    (p q : Mix (Fin n)) (v : Probe n d l) : Prop :=
  covers picks (sideOK tier b D δ (fun j i => A i j) p)
    (sideOK tier b D δ A q) v

/-- Inputs to the numerical width estimate are exactly the physical
opponent polytope's shell masses. All dimensions are finite, but the
opponent polytope itself need not be finite. -/
theorem conditional_side {F : Type*} [Fintype F] [DecidableEq F]
    (tier : Fin l → Fin H) (b D δ : Fin (H+1) → ℝ) (A : Fin n → Fin n → ℝ)
    (p : Mix (Fin n)) (o : Side n d l) (i : Fin (H+1))
    (block : Fin n → F) (m : F → ℝ) (hm : ∀ j, 0≤m j)
    (hA : ∀ a j, |A a j| ≤ 1) (hD : 0 ≤ D i) (nspos : 0 < ns i)
    (hv : ℝ) (vpos : 0≤hv)
    (bounds : ∀ v ∈ opponents tier b o, ∀ f, (∑ a : Fin n with block a = f,v a) ≤ m f)
    (prec : D i*(Real.sqrt (2/(ns i:ℝ))*(2*GapRad.width block m + Real.sqrt hv)) ≤ δ i) :
    (∑ z : Fin (ns i) → Fin n, SamplingHit.drawWeight p.val z *
      GapThresholdCoverTree.miss (sideOK tier b D δ A p i z o)) ≤ Real.exp (-hv) := by
  rw [miss_filter]
  apply GapRad.local_cover_width block m hm A hA (fun (v : opponents tier b o) a => v.val a)
    (fun v => v.property.1.1) (fun v => v.property.1.2.le) (fun v => bounds _ v.property)
    p.val p.property.1 p.property.2 (D i) hD (ns i) nspos hv (δ i) vpos prec

omit [NeZero n] in
theorem stage_covers (tier : Fin l → Fin H) (b D δ : Fin (H+1) → ℝ)
    (picks : ∀ i, Pick d l (ns i))
    (sub : ∀ (o : Side n d l) i, Set.range (get (picks i) o) ⊆
      GapExecSolver.cumulative tier o.1 o.2 i)
    (hd : 0 < d) (hb : ∀ j, 0 ≤ b j) (A : Board n)
    (hA : ∀ i j, mat A i j ∈ Set.Icc 0 1)
    (p q : Mix (Fin n)) (v : Probe n d l) (good : Covered tier b D δ picks (mat A) p q v) :
    let S := GapExecSolver.stage tier b hd hb v A hA
    ∀ i : Fin (H+1),
      ColumnCover (fun (_ : Unit) r => dot S.y (mat A r))
        (GapExecSolver.cumulative tier v.smallRows v.largeRows i) (fun j => D i*p.val j) (δ i) ∧
      ColumnCover (fun (_ : Unit) j => dot S.x (fun r => mat A r j))
        (GapExecSolver.cumulative tier v.smallCols v.largeCols i) (fun j => D i*q.val j) (δ i) := by
  intro S i
  obtain ⟨r,c⟩ := good i
  have row : S.x ∈ opponents tier b (rows v) := S.hx
  have col : S.y ∈ opponents tier b (cols v) := S.hy
  exact ⟨GapRad.fits_to_label_cover _ _ _ _ _ (sub (rows v) i)
    (fun _ : Unit => (⟨S.y,col⟩ : opponents tier b (cols v))) r,
    GapRad.fits_to_label_cover _ _ _ _ _ (sub (cols v) i)
    (fun _ : Unit => (⟨S.x,row⟩ : opponents tier b (rows v))) c⟩

theorem first_bound (tier : Fin l → Fin H) (b D δ : Fin (H+1) → ℝ)
    (picks : ∀ i, Pick d l (ns i)) (A : Fin n → Fin n → ℝ)
    (x y : Mix (Fin n)) (v : ℝ)
    (row : ∀ i (o : Side n d l), (∑ z : Fin (ns i) → Fin n, SamplingHit.drawWeight x.val z *
      GapThresholdCoverTree.miss (sideOK tier b D δ (fun j a => A a j) x i z o)) ≤ Real.exp (-v))
    (col : ∀ i (o : Side n d l), (∑ z : Fin (ns i) → Fin n, SamplingHit.drawWeight y.val z *
      GapThresholdCoverTree.miss (sideOK tier b D δ A y i z o)) ≤ Real.exp (-v)) :
    (∑ p : Probe n d l, GapExecDraw.probeWeight x y p *
      GapThresholdCoverTree.miss (Covered tier b D δ picks A x y p)) ≤
        (H+1:ℕ)*((2:ℝ)*Real.exp (-v)) := by
  apply (one_step x y picks _ _ _ _ row col).trans
  simp [two_mul,mul_add]

#print axioms conditional_side
#print axioms stage_covers
#print axioms first_bound
end
end Paper01.GapProbeFitLaw
