import Edge2AdviceLayout
import Edge2AdvicePromise
import Edge2Coarse

namespace Edge2.Advice
open Finset Filter MeasureTheory Coarse
noncomputable section
universe u
variable {n N d k K : ℕ} {s s0 Q p : ℝ}
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def coarseMap (N : ℕ) : CellMap N N (Fin N) (Fin N) :=
  ⟨fun i j => (i,j),fun _ _ x => x⟩

def clean (r : Rates) (d : ℕ) (B : Board N N) := ¬poor r B ∧ covers d B
def test (r : Rates) (d : ℕ) (y : Vec N) (B : Board N N) :=
  (Dist y ∧ Spread d y) ∧ ∀ i, pay y (B i) ≤ threshold r

theorem coarseHard {r : Rates} (hn : 0 < N) (hd : 0 < d) (hk : 0 < k)
    (hr : OK r) (hp : Strict p)
    (num : Coarse.allowance r p N d +
      (Coarse.smoothError N N k r p + coverError N N d r) ≤ 5/12) :
    Hard N N d (Coarse.priorLaw N N r p) (clean r d) (test r d) (Coarse.allowance r p N d) := by
  have hp' : Dist (Coarse.priorLaw N N r p) := Coarse.densityDist hr (fun _ => hp)
  refine ⟨hn,hd,hp',(Real.exp_pos _).le,?_,fun t => Coarse.expectedCost t hd hr hp⟩
  have le (B : Board N N) :
      flag (¬clean r d B) ≤ flag (poor r B) + flag (¬covers d B) := by
    by_cases h : poor r B
    · rw [flag_yes h]
      exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
    simp only [clean,h,not_false_eq_true,true_and,flag_no (show ¬False from id),zero_add,le_refl]
  have prob := hp'.mono le
  rw [E_add] at prob
  exact (add_le_add le_rfl (prob.trans (add_le_add
    (Coarse.smoothBound hr hp hk N hn) (coverBound hr hp N N d)))).trans num

theorem coarseEnd (hK : 0 < K) (h : K ≤ n) (nr : K+N ≤ n) (nc : N ≤ n/K)
    (hn : 0 < N) (hd : 0 < d) (hk : 0 < k)
    {r : Rates} (hr : OK r) (hp : Strict p) (hs : s ≤ r.s)
    (pub : r.p+r.e = 1/(K:ℝ))
    (num : Coarse.allowance r p N d +
      (Coarse.smoothError N N k r p + coverError N N d r) ≤ 5/12)
    (alg : Solver (standard hK h) μ s Q) : (N:ℝ)*d/128 ≤ Q := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨b,_⟩ := arrange (J:=Fin N) (I:=Fin N) hK h (fun _ => ()) (by simpa) (by simpa)
  apply transfer b (coarseMap N) hK (coarseHard hn hd hk hr hp num) id _ _ alg
  · intro B g
    obtain ⟨z,hz,fit⟩ := not_not.mp g.1
    refine ⟨z,hz,fun i u => ?_⟩
    have e : multiplicity b u = K := by
      simp [multiplicity,flag]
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

theorem coarse (K : ℕ) (hK : 0 < K) (hs : 0 < s0) (hu : 1/(K:ℝ)+s0 < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n (h : K ≤ n), K+N ≤ n → N ≤ n/K → ∀ x : ℝ, x ≤ s0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : ℝ},
      Solver (standard hK h) μ x Q → c*N*Real.log (Real.log N) ≤ Q := by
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
  have le := coarseEnd hK h nr nc hn hd hk hr hp hx (by dsimp [r,z];ring) num alg
  linarith only [le,loss]
#print axioms coarseEnd
#print axioms coarse
end
end Edge2.Advice