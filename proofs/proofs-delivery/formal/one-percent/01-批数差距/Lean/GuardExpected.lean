import GuardHardRisk
import NearExpected

/-! Apply deterministic hard-world counting to arbitrary private tapes with
an input-wise expected query budget in the paper's original entry model. -/
namespace Paper01.GuardExpected
open MeasureTheory NearModel NearBoards NearSimulation GuardReplay

theorem comparison {n r k : ℕ} [NeZero n] {t : ℕ → ℕ}
    (h : Thresholds n r t) (inner : t 1<k) (hkn : k≤n)
    (hrn : r<n) (R : ℕ) (hr : R ≤ 2*r) (s p : ℝ) (hp : 0≤p)
    (first : (r:ℝ)*k/(n*n) ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ) * (sizes k t (a+1):ℝ) /
      (sizes k t a:ℝ) ≤ p)
    (slack : (r:ℝ)*s < 1)
    (tail : 1/((1-(r:ℝ)*s)*(sizes k t (r-1):ℝ)) ≤ 1/2)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ)
    (alg : HasAlgorithm (n:=n) μ .value (s/2) R q ∨ HasAlgorithm (n:=n) μ .gap s R q) :
    0≤q ∧ (7/12:ℝ) ≤ 1/2 + (⌈12*q⌉₊:ℝ)*p := by
  rcases alg with val | gap
  · let F (i : Bool × World n) := GuardPayoffs.guard r t k i.2.1 i.2.2 i.1
    have hb (i : Bool × World n) : Binary (F i) := GuardPayoffs.guard_binary _ _ _ _
    have hr' : (0:ℝ) < r := by exact_mod_cast h.positive
    have sep : 2*(s/2) < 1/(r:ℝ) := (lt_div_iff₀ hr').mpr (by nlinarith only [slack])
    exact NearExpected.transfer μ .value (s/2) q R F hb val (fun B => 1/2+B*p)
      (fun B ask out => GuardHardRisk.hard_value h inner hkn hrn R B hr (s/2) p hp first ratio sep ask out)
  · let F (w : World n) := GuardPayoffs.guard r t k w.1 w.2 false
    have hb (w : World n) : Binary (F w) := GuardPayoffs.guard_binary _ _ _ _
    have H := NearExpected.transfer μ .gap s q R F hb gap
      (fun B => B*p+1/((1-(r:ℝ)*s)*(sizes k t (r-1):ℝ)))
      (fun B ask out => GuardHardRisk.hard_gap h inner hkn hrn R B hr s p hp first ratio
        (sub_pos.mpr slack) ask out)
    exact ⟨H.1,by linarith only [H.2,tail]⟩

#print axioms comparison
end Paper01.GuardExpected
