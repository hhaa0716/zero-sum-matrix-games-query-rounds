import G7General
import Batch2Lot

/-! Appendix G.2. A joint law is unrestricted. Only the one-sided deviations
are evaluated on its marginals. The realized payoff uses the original law.
The simulator preserves each complete history and distinct query cost. -/
namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
open Finset Batch2
noncomputable section
universe u
variable {n : ℕ} {s Q : ℝ}

abbrev Joint (n : ℕ) := Mix (Cell n)

def marginals (p : Joint n) : Actions n :=
  (⟨fun i => ∑ j, p.val (i,j), fun i => sum_nonneg (fun j _ => p.property.1 (i,j)), by
    exact (Fintype.sum_prod_type p.val).symm.trans p.property.2⟩,
   ⟨fun j => ∑ i, p.val (i,j), fun j => sum_nonneg (fun i _ => p.property.1 (i,j)), by
    exact (Fintype.sum_prod_type_right p.val).symm.trans p.property.2⟩)

def product (p : Actions n) : Joint n :=
  ⟨Lot.joint p.1.val (fun _ => p.2.val), Lot.joint_prob p.1.property (fun _ => p.2.property)⟩

def CCE (A : Bi n) (s : ℝ) (p : Joint n) : Prop :=
  (∀ i, rowU A (marginals p) i ≤ E p.val (fun c => ((A c).1:ℝ)) + s) ∧
  (∀ j, colU A (marginals p) j ≤ E p.val (fun c => ((A c).2:ℝ)) + s)

theorem marginals_product (p : Actions n) : marginals (product p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change (∑ j, p.1.val i * p.2.val j) = p.1.val i
    rw [← mul_sum,p.2.property.2,mul_one]
  · apply Subtype.ext
    funext j
    change (∑ i, p.1.val i * p.2.val j) = p.2.val j
    rw [← sum_mul,p.1.property.2,one_mul]

theorem nash_to_cce {A : Bi n} {p : Actions n} (h : Nash A s p) : CCE A s (product p) := by
  unfold CCE
  rw [marginals_product]
  have hR : E (product p).val (fun c => ((A c).1:ℝ)) = E p.1.val (rowU A p) :=
    Lot.split p.1.val (fun _ => p.2.val) (fun c => ((A c).1:ℝ))
  have hC : E (product p).val (fun c => ((A c).2:ℝ)) = E p.2.val (colU A p) := by
    unfold E colU
    rw [Fintype.sum_prod_type_right]
    simp only [E,product,Lot.joint,mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [hR,hC]
  exact h

theorem cce_spike (i : Fin n) {p : Joint n}
    (h : CCE (liftA (fun j _ => if j=i then 1 else 0)) s p) :
    1-s ≤ (marginals p).1.val i := by
  let A := liftA (fun j _ => if j=i then 1 else 0)
  have r : rowU A (marginals p) i = 1 := by
    simp only [rowU,A,liftA,if_true,Rat.cast_one,E_const (marginals p).2.property]
  have c : E p.val (fun a => ((A a).1:ℝ)) = (marginals p).1.val i := by
    rw [E,Fintype.sum_prod_type]
    rw [sum_eq_single i]
    · simp [A,liftA,marginals]
    · intro j _ hji
      simp [A,liftA,hji]
    · simp
  have g : rowU A (marginals p) i ≤ E p.val (fun a => ((A a).1:ℝ)) + s := h.1 i
  rw [r,c] at g
  linarith

theorem cce_sumGap [NeZero n] (A : MatrixInput n) (p : Joint n)
    (h : CCE (liftA A) s p) :
    fullGap (Edge2.RealBoard A) (marginals p).1 (marginals p).2 ≤ 2*s := by
  let C := fun j => E (marginals p).1.val (fun i => Edge2.RealBoard A i j)
  let w := E p.val (fun c => ((liftA A c).1:ℝ))
  have eq : colU (liftA A) (marginals p) = fun j => 1-C j := by
    funext j
    simp only [colU,liftA,Rat.cast_sub,Rat.cast_one,E_sub,E_const (marginals p).1.property]
    rfl
  have cancel : E p.val (fun c => ((liftA A c).2:ℝ)) = 1-w := by
    simp only [liftA,Rat.cast_sub,Rat.cast_one,E_sub,E_const p.property]
    rfl
  have b1 : univ.sup' univ_nonempty (fun i => mean (marginals p).2 (Edge2.RealBoard A i)) ≤ w+s :=
    sup'_le _ _ (fun i _ => h.1 i)
  have b2 : w-s ≤ univ.inf' univ_nonempty C := by
    apply le_inf'
    intro j _
    have hj := h.2 j
    rw [eq,cancel] at hj
    linarith
  change _ - univ.inf' univ_nonempty C ≤ 2*s
  exact (sub_le_sub b1 b2).trans (by linarith)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
def GeneralCCE (n : ℕ) (μ : Measure Ω) (ε Q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) (ℚ × ℚ)) (out : Ω → Report n → Joint n)
    (Y : Bi n → Ω → Joint n) (C : Bi n → Ω → ℝ) (W : Bi n → Set Ω),
    ∀ A : Bi n, bounded A →
      (∀ w, ∃ t, ∀ k, t ≤ k → let h := Adaptive.run (ask w) (fun _ => A) k
        out w h = Y A w ∧ ((addresses h).card:ℝ) = C A w) ∧
      MeasurableSet (W A) ∧ 2/3 ≤ μ.real (W A) ∧
      (∀ w ∈ W A, CCE A ε (Y A w)) ∧
      Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q

theorem general_to_cce (h : General n μ s Q) : GeneralCCE n μ s Q := by
  obtain ⟨ask,out,Y,C,W,alg⟩ := h
  refine ⟨ask,fun w t => product (out w t),fun A w => product (Y A w),C,W,?_⟩
  intro A a
  obtain ⟨stop,hm,hp,hwin,hi,hq⟩ := alg A a
  refine ⟨?_,hm,hp,fun w hw => nash_to_cce (hwin w hw),hi,hq⟩
  intro w
  obtain ⟨t,ht⟩ := stop w
  exact ⟨t,fun k hk => ⟨congrArg product (ht k hk).1,(ht k hk).2⟩⟩

theorem cce_reduction [NeZero n] (h : GeneralCCE n μ s Q) : HaltingColumn n μ (2*s) Q := by
  obtain ⟨ask,out,Y,C,W,ok⟩ := h
  refine ⟨fun w => simulated (ask w),fun w h => (marginals (out w (enrich h))).2,
    fun A w => (marginals (Y (liftA A) w)).2,fun A => C (liftA A),fun A => W (liftA A),?_⟩
  intro A hA
  obtain ⟨stop,hm,hp,hwin,hi,hq⟩ := ok (liftA A) (liftOk hA)
  refine ⟨?_,hm,hp,fun w hw => Edge2.gapSecure A _ _ (cce_sumGap A _ (hwin w hw)),hi,hq⟩
  intro w
  obtain ⟨t,ht⟩ := stop w
  refine ⟨t,?_⟩
  intro k hk
  have e := ht k hk
  dsimp only at e
  rw [← answers] at e
  rw [costSame] at e
  exact ⟨congrArg (fun p => (marginals p).2) e.1,e.2⟩

open Edge2.Coarse.Stair

theorem cce_superlinear {ε : ℝ} (h : 0 ≤ ε) (h1 : ε < 1/2) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ}, GeneralCCE n μ ε Q → b*n ≤ Q := by
  rcases h.eq_or_lt with rfl|p
  · have d := diverges 2
    obtain ⟨c,hc,H⟩ := Edge2.Coarse.Stair.lower.{u} 1 (by decide) (1/4) (by norm_num) (by norm_num)
    have up : Tendsto (fun n : ℕ => logN 2 n) atTop atTop := d.comp tendsto_natCast_atTop_atTop
    filter_upwards [H,eventually_ge_atTop (1:ℕ),up.eventually (eventually_ge_atTop (b/c))]
      with k hk k1 a
    let : NeZero k := ⟨by omega⟩
    intro Ω m μ prob q alg
    apply le_trans _ (hk _ (by norm_num : (2:ℝ)*0 ≤ 1/4) μ (Or.inl (cce_reduction alg)))
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp a) (Nat.cast_nonneg k)]
  · filter_upwards [superlinear.{u} (2*ε) (by linarith) (by linarith) b,
      eventually_ge_atTop (1:ℕ)] with k hk k1
    let : NeZero k := ⟨by omega⟩
    intro Ω m μ prob q alg
    exact hk μ (Or.inl (cce_reduction alg))

theorem cce_loglog {ε : ℝ} (h : 0 ≤ ε) (h1 : ε < 1/4) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ}, GeneralCCE n μ ε Q → c*n*log (log n) ≤ Q := by
  obtain ⟨c,hc,H⟩ := Edge2.Coarse.coarseLower.{u} (ε+1/4) (by linarith) (by linarith)
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with k hk k1
  let : NeZero k := ⟨by omega⟩
  intro Ω m μ prob q alg
  exact hk _ (by linarith : 2*ε ≤ ε+1/4) μ (Or.inl (cce_reduction alg))

#print axioms nash_to_cce
#print axioms cce_spike
#print axioms general_to_cce
#print axioms cce_sumGap
#print axioms cce_reduction
#print axioms cce_superlinear
#print axioms cce_loglog
end
end Complexity



