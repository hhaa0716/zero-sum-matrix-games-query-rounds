import R5Public

namespace PublicRounds
open Edge2 hiding mean avg
open Edge2.Advice Finset Real MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.FirstReadNormalForm Paper01.Upper.IntervalSolver
open Paper01.FrontBitPay
open scoped Classical
noncomputable section
variable {n N h l m L d K R : ℕ} {s q a : ℝ}

open Filter
universe u
variable {p : Public n K} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Algorithm (p : Public n K) (μ : Measure Ω) (s : ℝ) (R : ℕ) (Q : ℝ) :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)),
    ∀ A : MatrixInput n, Promised p A →
      let cost := fun w => (addresses (observe ask R A w)).card
      let wins := {w | Secure s A (out w (observe ask R A w))}
      Measurable cost ∧ Integrable (fun w => (cost w:ℝ)) μ ∧
      (∫ w, (cost w:ℝ) ∂μ) ≤ Q ∧ MeasurableSet wins ∧ (2/3:ℝ) ≤ μ.real wins

def Feasible {K : ℕ} (hK : 0<K) (a s : ℝ) (R : ℕ) :=
  ∃ price : ℕ → ℝ, FrontBudget.ExponentBudget a price ∧
    ∀ᶠ n : ℕ in atTop, ∀ h : K ≤ n, ∃ (Ω : Type u) (m : MeasurableSpace Ω),
      letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ Algorithm (standard hK h) μ s R (price n)

def Hard {W : Type} (A : W → MatrixInput n) [Fintype W] (s : ℝ) (R : ℕ) (rho tail : ℝ) :=
  ∀ (B : ℕ) (ask : Rule (Cell n) ℚ) (read : Transcript (Cell n) ℚ → Mix (Fin n)),
    (↑(univ.filter (fun w => Secure s (A w)
      (read (FrontTransfer.cappedTrace ask B R (A w))))).card:ℝ) ≤
        ((B:ℝ)*rho+tail) * Fintype.card W

theorem necessary {W : Type} [Fintype W] [Nonempty W] (A : W → MatrixInput n)
    (prom : ∀ w, Promised p (A w)) {rho tail : ℝ} (hard : Hard A s R rho tail)
    (alg : Algorithm p μ s R q) :
    (7/12:ℝ) ≤ (⌈12*q⌉₊ : ℝ)*rho+tail := by
  obtain ⟨ask,read,perf⟩ := alg
  obtain ⟨pay,out,id⟩ := normalize ask read R
  have ok (w : W) :=
    perf (A w) (prom w)
  have cc (w : W) (ω : Ω) :
      queryCount (observe pay R (A w) ω) = (addresses (observe ask R (A w) ω)).card :=
    (id ω (fun c => A w c.1 c.2)).2
  have oo (w : W) (ω : Ω) :
      out ω (observe pay R (A w) ω) = read ω (observe ask R (A w) ω) :=
    (id ω (fun c => A w c.1 c.2)).1
  apply RandomTransfer.average_after_capping μ pay (fun w (x : Cell n) => A w x.1 x.2) R
    (fun w ω tr => Secure s (A w) (out ω tr)) q
  · intro w
    change Measurable (fun ω => queryCount (observe pay R (A w) ω))
    simpa only [cc] using (ok w).1
  · intro w
    change Integrable (fun ω => (queryCount (observe pay R (A w) ω):ℝ)) μ
    simpa only [cc] using (ok w).2.1
  · intro w
    change (∫ ω, (queryCount (observe pay R (A w) ω):ℝ) ∂μ) ≤ q
    simpa only [cc] using (ok w).2.2.1
  · intro w
    change MeasurableSet {ω | Secure s (A w) (out ω (observe pay R (A w) ω))}
    simpa only [oo] using (ok w).2.2.2.1
  · intro w
    change 2/3 ≤ μ.real {ω | Secure s (A w) (out ω (observe pay R (A w) ω))}
    simpa only [oo] using (ok w).2.2.2.2
  · exact fun ω => hard _ (pay ω) (out ω)

theorem zero_to_solver (alg : Algorithm p μ s 0 q) : Solver p μ s 0 := by
  obtain ⟨ask,out,perf⟩ := alg
  refine ⟨fun _ _ _ => [],fun ω _ => out ω [],fun _ ω => out ω [],fun _ _ => 0,
    fun A => {ω | Secure s A (out ω [])},?_⟩
  intro A h
  refine ⟨?_,(perf A h).2.2.2.1,(perf A h).2.2.2.2,fun _ a => a,integrable_const _,by simp⟩
  intro w
  refine ⟨0,fun k _ => ⟨rfl,?_⟩⟩
  unfold observe
  induction k with
  | zero => simp [Adaptive.run,addresses]
  | succ k ih => simpa [Adaptive.run,addresses] using ih

theorem positive {s0 : ℝ} {hK : 0<K} (hs : 0<s0) (hu : 1/(K:ℝ)+s0 < 1/2) (hs0 : s ≤ s0)
    (run : Feasible.{u} hK a s R) : 0<R := by
  by_contra! e
  obtain rfl : R=0 := by omega
  obtain ⟨price,_,fam⟩ := run
  obtain ⟨c,hc,tail⟩ := coarse.{u} K hK hs hu
  have x : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,bound,v,hn⟩ := (tail.and (((tendsto_log_atTop.comp x).eventually
    (eventually_gt_atTop 0)).and (eventually_gt_atTop (0:ℕ)))).exists
  obtain ⟨n,solve,r1,r2⟩ := (fam.and ((eventually_ge_atTop (K+N)).and
    (eventually_ge_atTop (N*K)))).exists
  have k : K≤n := by omega
  obtain ⟨Ω,m,μ,prob,alg⟩ := solve k
  let := m
  let := prob
  have bad := bound n k r1 ((Nat.le_div_iff_mul_le hK).mpr r2) s hs0 μ (zero_to_solver alg)
  have u1 : 0 < log (log N) := v
  exact (show 0 < c*(N:ℝ)*log (log N) by positivity).not_ge bad

#print axioms necessary
#print axioms positive
end
end PublicRounds

