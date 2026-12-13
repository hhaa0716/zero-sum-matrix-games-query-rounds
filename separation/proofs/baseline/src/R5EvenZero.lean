import R5Balanced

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

def Loose (F : Partition K) (a s : ℝ) (R : ℕ) :=
  ∃ price : ℕ → ℝ, FrontBudget.ExponentBudget a price ∧
    ∀ᶠ n : ℕ in atTop, ∀ h : K ≤ n, ∃ (Ω : Type u) (m : MeasurableSpace Ω),
      letI := m
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ Algorithm (F n h) μ s R (price n)


section
open Edge2.Coarse
variable {k : ℕ} {s0 Q p : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem all_coarseEnd {F : Partition K} (good : Balanced F) (hK : 0 < K) (h : K ≤ n) (nr : K+N ≤ n) (nc : N ≤ n/K)
    (hn : 0 < N) (hd : 0 < d) (hk : 0 < k)
    {r : Rates} (hr : OK r) (hp : Strict p) (hs : s ≤ r.s)
    (pub : r.p+r.e = 1/(K:ℝ))
    (num : Coarse.allowance r p N d +
      (Coarse.smoothError N N k r p + coverError N N d r) ≤ 5/12)
    (alg : Solver (F n h) μ s Q) : (N:ℝ)*d/128 ≤ Q := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨b,_⟩ := arrange_any (J:=Fin N) good hK h (by simpa) (by simpa)
  apply transfer b (coarseMap N) hK (coarseHard hn hd hk hr hp num) id _ _ alg
  · intro B g
    obtain ⟨z,hz,fit⟩ := not_not.mp g.1
    refine ⟨z,hz,fun i u => ?_⟩
    have e : Edge2.Advice.multiplicity b u = K := by
      simp [Edge2.Advice.multiplicity,Edge2.flag]
    rw [e]
    have le := fit i
    rw [pub] at le
    rw [le_div_iff₀ (by positivity),mul_comm] at le
    exact le
  · intro B g z hz fit
    have he (i : Fin N) : pay z (B i) ≤ threshold r := by
      have e := fit i
      rw [Fintype.card_unit,Nat.cast_one,one_mul,← pub] at e
      exact e.trans (add_le_add le_rfl hs)
    exact ⟨⟨hz,coverSpread hr g.2 hz he⟩,he⟩

theorem all_coarse (K : ℕ) {F : Partition K} (good : Balanced F) (hK : 0 < K) (hs : 0 < s0) (hu : 1/(K:ℝ)+s0 < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n (h : K ≤ n), K+N ≤ n → N ≤ n/K → ∀ x : ℝ, x ≤ s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      Solver (F n h) μ x Q → c*N*Real.log (Real.log N) ≤ Q := by
  let z : ℝ := 1/K
  have pz : 0 < z := by unfold z;positivity
  have hu' : z+s0 < 1/2 := hu
  let r : Rates := ⟨z/2,1/2+z+s0,z/2,s0⟩
  have hr : OK r := by
    constructor
    · constructor <;> dsimp [r] <;> linarith
    · constructor <;> dsimp [r] <;> linarith
    · dsimp [r];linarith
    · dsimp [r];linarith
    · exact hs
    · unfold threshold;dsimp [r];linarith
  obtain ⟨c,hc,E⟩ := Coarse.parameters hr
  refine ⟨c/16,by positivity,?_⟩
  filter_upwards [E] with N a
  obtain ⟨k,d,v,hn,hk,hd,hp,loss,num⟩ := a
  intro n h nr nc x hx Ω m μ prob q alg
  have le := all_coarseEnd good hK h nr nc hn hd hk hr hp hx (by dsimp [r,z];ring) num alg
  linarith only [le,loss]
end

theorem all_positive {F : Partition K} (good : Balanced F) {s0 : ℝ} {hK : 0<K} (hs : 0<s0) (hu : 1/(K:ℝ)+s0 < 1/2) (hs0 : s ≤ s0)
    (run : Loose.{u} F a s R) : 0<R := by
  by_contra! e
  obtain rfl : R=0 := by omega
  obtain ⟨price,_,fam⟩ := run
  obtain ⟨c,hc,tail⟩ := all_coarse.{u} K good hK hs hu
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


#print axioms all_coarseEnd
#print axioms all_positive

end
end PublicRounds

