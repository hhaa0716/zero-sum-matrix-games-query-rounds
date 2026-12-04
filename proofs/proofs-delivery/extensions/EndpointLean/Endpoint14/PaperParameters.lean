import Endpoint14.ParameterBridge
import Endpoint14.PhysicalLower

namespace Endpoint14.PaperParameters

open Filter MeasureTheory ParameterBridge TreeWeights PrefixCount PhysicalReplay
  PhysicalTree PhysicalLower Paper01.Adaptive ReplayPhase

noncomputable section

/-- These finite conditions use the segment length k+1 and the actual
integer cap passed to the adaptive, repeat-aware physical estimator. -/
structure Ready (C x y η : ℝ) (n a k R m g cap : ℕ) : Prop where
  dimension : 2 ≤ n
  xPos : 0 < x
  alphabet : 2 ≤ m
  units : 0 < g
  buckets : 0 < R
  capPos : 0 < cap
  timeLower : x*Real.sqrt (η/y)/4096 ≤ ((2^a*(k+1):ℕ):ℝ)
  colSpace : (2^a*m^(k+1)+2*2^a-1)+g ≤ n/2
  rowSpace : 3*2^a+g+(2^a*(k+1))*R+1 ≤ n/2
  density : 1/(2*(g:ℝ)) + 8*(((2^a*m^(k+1)+2*2^a-1:ℕ):ℝ)+8)/(n:ℝ) ≤ (1+η)/x
  conflict : (cap:ℝ)/((R:ℝ)*m) < 1/6
  accuracy : 2*(1/(2*x)) < 1/(2*((denominator a (2^a*(k+1)) : ℝ)+g))
  budget : C*(n:ℝ)*x^3 ≤ (cap:ℝ)/12

/-- A single dimension threshold works for the entire allowed η range.
The additional unit in 12*C+1 covers the ceiling of the hard budget. -/
theorem paper_parameters (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, let x := logSize n
      let y := logLogSize n
      ∀ η : ℝ, 1/y ≤ η → η ≤ 1 →
        let a := exponent y η
        let L := length x y
        let T := leaves y η * L
        let R := (n/2)/(4*(T+1))
        let m := ⌈x^6⌉₊
        let g := unitCount x η
        let cap := ⌈12*C*(n:ℝ)*x^3⌉₊
        Ready C x y η n a (L-1) R m g cap := by
  have limx : Tendsto logSize atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [resources (12*C+1) (by linarith), limx.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with n geom hx hn
  dsimp only
  intro η lo hi
  let x := logSize n
  let y := logLogSize n
  let a := exponent y η
  let h := leaves y η
  let L := length x y
  let k := L-1
  let T := h*L
  let R := (n/2)/(4*(T+1))
  let m := ⌈x^6⌉₊
  let g := unitCount x η
  let cap := ⌈12*C*(n:ℝ)*x^3⌉₊
  let K := h*m^L+2*h-1
  change Ready C x y η n a k R m g cap
  obtain ⟨hL,hm,hg,hR,time,_timeMax,_den,_denMax,gap,_kBound,cols,rows,density,rate⟩ :=
    geom η lo hi
  have Lpos : 0 < L := hL
  have len : k+1 = L := by dsimp [k]; omega
  have times : 2^a*(k+1) = T := by rw [len]; rfl
  have columns : 2^a*m^(k+1)+2*2^a-1 = K := by rw [len]; rfl
  have xOne : 1 ≤ x := hx
  have xPos : 0 < x := by linarith
  have nOne : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have nPos : 0 < (n:ℝ) := by linarith
  have reserve : 1 ≤ (n:ℝ)*x^3 := by
    calc
      1 = (1:ℝ)*1 := by norm_num
      _ ≤ (n:ℝ)*x^3 := mul_le_mul nOne (one_le_pow₀ xOne) zero_le_one (Nat.cast_nonneg n)
  have Bpos : 0 < 12*C*(n:ℝ)*x^3 := by positivity
  have capPos : 0 < cap := Nat.ceil_pos.mpr Bpos
  have capRound : (cap:ℝ) < 12*C*(n:ℝ)*x^3+1 := Nat.ceil_lt_add_one Bpos.le
  have capUp : (cap:ℝ) ≤ (12*C+1)*(n:ℝ)*x^3 := by nlinarith only [capRound,reserve]
  have capLo : 12*C*(n:ℝ)*x^3 ≤ (cap:ℝ) := Nat.le_ceil _
  have rpos : 0 < R := hR
  have mpos : 0 < m := by have hm' : 2 ≤ m := hm; omega
  have rmPos : 0 < (R:ℝ)*m := by exact_mod_cast Nat.mul_pos rpos mpos
  have charge : (cap:ℝ)/((R:ℝ)*m) < 1/6 := calc
    _ ≤ ((12*C+1)*(n:ℝ)*x^3)/((R:ℝ)*m) := div_le_div_of_nonneg_right capUp rmPos.le
    _ < 1/24 := rate
    _ < _ := by norm_num
  have sep : 2*(1/(2*x)) = 1/x := by field_simp [xPos.ne']
  refine ⟨hn,xPos,hm,hg,hR,capPos,?_,?_,?_,?_,charge,?_,?_⟩
  · rw [times]
    exact time
  · rw [columns]
    exact cols
  · rw [times]
    exact rows
  · rw [columns]
    exact density
  · rw [sep,times]
    exact gap
  · linarith only [capLo]

/-- Instantiate the physical lower bound at the unrelaxed paper precision
and transfer its strict integral inequality back to the given C budget. -/
theorem at_paper_precision {C x y η : ℝ} {n a k R m g cap : ℕ}
    (ok : Ready C x y η n a k R m g cap) {P : Type} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (layout : P → LayoutCell a k R m g)
    (ask : Ω → Rule P ℚ) (output : Ω → Transcript P ℚ → ℝ) (rounds : ℕ)
    (early : rounds ≤ 2^a*(k+1)) (S : Bool → World a k R m → Set Ω)
    (meas : ∀ b w, MeasurableSet (S b w)) (win : ∀ b w, (2:ℝ)/3 ≤ μ.real (S b w))
    (correct : ∀ b w ω, ω ∈ S b w →
      |output ω (history layout (ask ω) rounds w b)-(value a k g b:ℝ)| ≤ 1/(2*x))
    (costMeas : ∀ b w, MeasurableSet {ω | distinctQueries (history layout (ask ω) rounds w b) ≤ cap})
    (costInt : ∀ b w, Integrable (fun ω =>
      (distinctQueries (history layout (ask ω) rounds w b) : ℝ)) μ) :
    ∃ b w, HiddenPath.HasValue (physical w b g) (value a k g b) ∧
      C*(n:ℝ)*x^3 < ∫ ω, (distinctQueries (history layout (ask ω) rounds w b) : ℝ) ∂μ := by
  obtain ⟨b,w,v,cost⟩ := expected_physical_purchases μ layout ask output rounds cap early
    ok.capPos ok.buckets ok.alphabet ok.conflict (1/(2*x)) ok.accuracy S meas win correct costMeas costInt
  exact ⟨b,w,v,ok.budget.trans_lt cost⟩

end
end Endpoint14.PaperParameters
