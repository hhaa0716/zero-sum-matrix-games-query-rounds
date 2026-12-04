import GapProbeFitLaw
import GapTierFirst
import GapTierMeasured

/-! Base and supplementary-slot selections for the inverse-log schedule. -/
namespace Paper01.GapTierProbe
open Finset GapProbeMarginal GapTierPhysical GapTierParams GapTierFirst
open BinaryReduction.FrontTwoBatch FrontHistLocal Upper.IntervalSolver
noncomputable section
variable {eps K : ℝ} {n : ℕ} [NeZero n]

def picks (eps K : ℝ) (n : ℕ) (i : Fin (H eps n + 1)) :
    Pick (ds eps K n 0) (GapExecLayout.total (sizes eps K n)) (ds eps K n i.val) :=
  Fin.cases (Pick.small (Function.Embedding.refl _))
    (fun j => Pick.large (GapExecLayout.slot (sizes eps K n) j)) i

theorem subset (eps K : ℝ) (n : ℕ)
    (o : Side n (ds eps K n 0) (GapExecLayout.total (sizes eps K n)))
    (i : Fin (H eps n + 1)) :
    Set.range (get (picks eps K n i) o) ⊆ GapExecSolver.cumulative (assignment eps K n) o.1 o.2 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have pick0 : picks eps K n 0 = Pick.small (Function.Embedding.refl _) := by
      exact @Fin.cases_zero (H eps n) (fun j => Pick (ds eps K n 0)
        (GapExecLayout.total (sizes eps K n)) (ds eps K n j.val)) _ _
    rw [GapExecSolver.prefix_zero,pick0]
    rintro _ ⟨j,rfl⟩
    exact ⟨j,rfl⟩
  · exact GapExecLayout.layer_subset (sizes eps K n) o.1 o.2 j

def good (_p : Numbers eps K n) (A : Board n) (P Q : Mix (Fin n))
    (z : Pool eps K n) : Prop :=
  GapProbeFitLaw.Covered (assignment eps K n) (tail eps n)
    (fun i => Real.exp (level eps n i)) (fun _ => perTier eps n)
    (picks eps K n) (mat A) P Q z

set_option maxHeartbeats 1300000 in
private theorem local_one (p : Numbers eps K n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (P : Mix (Fin n)) (i : Fin (H eps n+1))
    (o : Side n (ds eps K n 0) (GapExecLayout.total (sizes eps K n))) :
    (∑ z : Fin (ds eps K n i.val) → Fin n, SamplingHit.drawWeight P.val z *
      GapThresholdCoverTree.miss (GapProbeFitLaw.sideOK (ns:=amount eps K n)
        (assignment eps K n) (tail eps n) (fun j => Real.exp (level eps n j))
        (fun _ => perTier eps n) A P i z o)) ≤ Real.exp (-(6*GapTierCost.y n)) := by
  classical
  let S := GapExecLayout.actualSet (sizes eps K n) o.1 o.2
  let F := GapTierMeasured.mass (a eps n) (GapTierCost.x n/10) (B eps n)
  have hxp : 0 < GapTierCost.x n := lt_of_lt_of_le zero_lt_one p.x_one
  have hap : 0 ≤ a eps n := by linarith [p.min_scale]
  have hBp : 0 ≤ B eps n := by linarith [p.B_one]
  have masspos (j : Option (Fin (H eps n+1))) : 0 ≤ F (GapTierPartition.level j) :=
    GapTierMeasured.mass_nonneg hap (by positivity) hBp _
  have size (j : Fin (H eps n+1)) : (S j).card ≤ ds eps K n j.val := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [S,GapExecLayout.actualSet] using (card_image_le (f:=o.1) (s:=univ))
    · simpa [S,GapExecLayout.actualSet] using
        (card_image_le (f:=fun k => o.2 (GapExecLayout.slot (sizes eps K n) j k)) (s:=univ))
  have bound := GapTierMeasured.scaled (c:=c eps) (k:=1/32) (K:=K)
    (show 0<c eps from div_pos p.eps_pos (by norm_num)) (by norm_num)
    (show 1≤K by linarith [p.K_large])
    (show 0<(n:ℝ) by exact_mod_cast p.n_pos) p.x_one p.y_one p.y_logK S size
  have hB : (1/32:ℝ)*Real.sqrt (c eps*GapTierCost.y n) = B eps n := by unfold B a; ring
  rw [hB] at bound
  have ps := p.cover i.val _ bound
  apply GapProbeFitLaw.conditional_side (ns:=amount eps K n) (assignment eps K n) (tail eps n)
    (fun j => Real.exp (level eps n j)) (fun _ => perTier eps n) A P o i
    (GapTierPartition.block S) (fun f => F (GapTierPartition.level f)) masspos hA
    (Real.exp_pos _).le (p.sizes_pos i.val) (6*GapTierCost.y n) (by linarith [p.y_one]) _ ps
  intro z hz f
  refine GapTierMeasured.shell_mass S z hz.1.1 (a:=a eps n) (z:=GapTierCost.x n/10)
    (B:=B eps n) ?_ f
  intro t ht
  cases t with
  | zero =>
    apply le_trans _ hz.1.2.le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hz.1.1 j)
  | succ t =>
    let j : Fin (H eps n+1) := ⟨t,by omega⟩
    have pref := GapExecLayout.partition_prefix (sizes eps K n) o.1 o.2 j
    have eq (v : Fin n) : v ∈ GapTierPartition.prefix S (t+1) ↔
        v ∈ GapExecSolver.cumulative (assignment eps K n) o.1 o.2 j := by
      change v ∈ (GapTierPartition.prefix S (j.val+1) : Set (Fin n)) ↔ _
      rw [pref]
    have outside := hz.2 j
    change (∑ v : Fin n with v ∉ GapExecSolver.cumulative (assignment eps K n) o.1 o.2 j,z v) ≤ _ at outside
    have rhs : GapTierMeasured.mass (a eps n) (GapTierCost.x n/10) (B eps n) (t+1) =
        tail eps n j := rfl
    rw [rhs]
    apply le_trans _ outside
    apply le_of_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [mem_filter,mem_univ,true_and,eq]

theorem covered_bound (p : Numbers eps K n) (A : Board n)
    (unit : ∀ i j, mat A i j ∈ Set.Icc (0:ℝ) 1) (P Q : Mix (Fin n)) :
    (∑ z : Pool eps K n, GapExecDraw.probeWeight P Q z *
      GapThresholdCoverTree.miss (good p A P Q z)) ≤ 2*(D eps n:ℝ)*alpha n := by
  have bd (i j : Fin n) : |mat A i j| ≤ 1 := by
    rw [abs_of_nonneg (unit i j).1]
    exact (unit i j).2
  have bound := GapProbeFitLaw.first_bound (assignment eps K n) (tail eps n)
    (fun j => Real.exp (level eps n j)) (fun _ => perTier eps n) (picks eps K n)
    (mat A) P Q (6*GapTierCost.y n)
    (fun i o => local_one p (fun j a => mat A a j) (fun _ _ => bd _ _) P i o)
    (fun i o => local_one p (mat A) bd Q i o)
  apply bound.trans_eq
  unfold alpha D
  rw [neg_mul]
  push_cast
  ring

#print axioms covered_bound

end
end Paper01.GapTierProbe
