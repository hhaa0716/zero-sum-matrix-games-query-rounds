import GapEndLowerBlock
import GapEndLowerEmulate
import NearRisk

/-! Hidden-column pairs embedded in a prescribed interval [0,cap].
The finite counting bound tests the original success event on the
promised board. A threshold is used only in each deterministic count. -/
open MeasureTheory
namespace Paper01.GapEndLowerFinite
open Adaptive Upper ValueQueryModel NearModel NearBoards NearSimulation
open scoped Classical
noncomputable section

def value {n : ℕ} [NeZero n] (A : MatrixInput n) : ℝ :=
  Upper.IntervalSolver.gameValue (fun i j => (A i j : ℝ))

def EndpointAlgorithm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) [NeZero n] (x cap : ℝ) (R : ℕ) (q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ),
    ∀ A : MatrixInput n, Binary A → value A ∈ Set.Icc (0:ℝ) cap →
      Upper.SparseMatching.Performance μ ask R A q
        {w | Good A (1/(2*x)) .value (out w (observe ask R A w))}

theorem comparison {n N r ℓ : ℕ} [NeZero n] [NeZero N]
    (sizes : ℕ → ℕ) (h : Thresholds n r sizes) (hrn : r < n)
    (fit : n+ℓ ≤ N) {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (denom : (r:ℝ)+ℓ < x) {cap : ℝ} (top : 1/((r:ℝ)+ℓ) ≤ cap)
    {R : ℕ} (hrnd : R ≤ 2*r-1) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ)
    (alg : EndpointAlgorithm μ N x cap R q) :
    0 ≤ q ∧ (7/12:ℝ) ≤ 1/2+(⌈12*q⌉₊:ℝ)*p := by
  classical
  let F (i : Bool × World n) := board r sizes i.2.1 i.2.2 i.1
  let G (i : Bool × World n) := GapEndLowerBlock.big fit (F i)
  have hr : 0 < (r:ℝ) := by exact_mod_cast h.positive
  have dpos : 0 < (r:ℝ)+ℓ := by positivity
  have gw (w : World n) : value (G (false,w)) = 0 :=
    GapEndLowerBlock.hidden_value fit h w.1 w.2 false
  have gs (w : World n) : value (G (true,w)) = 1/((r:ℝ)+ℓ) :=
    GapEndLowerBlock.hidden_value fit h w.1 w.2 true
  have sep : 1/x < 1/((r:ℝ)+ℓ) := one_div_lt_one_div_of_lt dpos denom
  obtain ⟨ask,out,performance⟩ := alg
  let small := fun w => GapEndLowerEmulate.translate
    (GapEndLowerBlock.addr fit) (GapEndLowerBlock.mask fit) (ask w)
  let recover (w : Ω) : Transcript (Cell n) ℚ → Transcript (Cell N) ℚ :=
    GapEndLowerEmulate.restore (GapEndLowerBlock.mask fit) (ask w)
  let success (i : Bool × World n) (w : Ω) (tr : Transcript (Cell n) ℚ) :=
    Good (G i) (1/(2*x)) .value (out w (recover w tr))
  have realrun (i : Bool × World n) (w : Ω) :
      recover w (observe small R (F i) w) = observe ask R (G i) w :=
    GapEndLowerEmulate.observe_restore (GapEndLowerBlock.addr fit) (GapEndLowerBlock.mask fit)
      ask R (F i) (G i) (fun c => (GapEndLowerBlock.big_oracle fit (F i) c).symm) w
  apply GapEndLowerEmulate.restricted_transfer μ q R F small success
  · intro i
    have promised : value (G i) ∈ Set.Icc (0:ℝ) cap := by
      rcases i with ⟨(_|_),w⟩
      · rw [gw]; exact ⟨le_rfl,(by positivity : 0 ≤ 1/((r:ℝ)+ℓ)).trans top⟩
      · rw [gs]; exact ⟨by positivity,top⟩
    have perf := performance (G i)
      (GapEndLowerBlock.big_binary fit (binary _ _ _ _ _)) promised
    have transfer := GapEndLowerEmulate.performance (GapEndLowerBlock.addr fit)
      (GapEndLowerBlock.mask fit) ask R (F i) (G i) q _
      (fun c => (GapEndLowerBlock.big_oracle fit (F i) c).symm) perf
    simpa only [success,realrun] using transfer
  · intro w
    let guess (tr : Transcript (Cell n) ℚ) : ℝ :=
      if out w (recover w tr) ≤ 1/(2*x) then 0 else 1/(r:ℝ)
    apply le_trans _ (NearRisk.hard_value r sizes h hrn R ⌈12*q⌉₊
      hrnd 0 p hp ratio (by simpa only [mul_zero] using (one_div_pos.mpr hr)) (small w) guess)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    let tr := run (capped (small w) ⌈12*q⌉₊) (fun _ p => F i p.1 p.2) R
    have good : |out w (recover w tr) - value (G i)| ≤ 1/(2*x) := hi
    change |guess tr - value (F i)| ≤ 0
    rcases i with ⟨(_|_),v⟩
    · rw [gw,sub_zero] at good
      have exactv : value (F (false,v)) = 0 := by
        simpa [value,F] using OutputMatch.certified_value (weak_value h v.1 v.2)
      rw [show guess tr = 0 from if_pos (abs_le.mp good).2,exactv]
      norm_num
    · rw [gs] at good
      have half : 1/x = 1/(2*x)+1/(2*x) := by field_simp; norm_num
      have win : ¬ out w (recover w tr) ≤ 1/(2*x) := by
        linarith only [(abs_le.mp good).1,sep,half]
      have exactv : value (F (true,v)) = 1/(r:ℝ) := by
        simpa [value,F] using OutputMatch.certified_value (strong_value h v.1 v.2)
      rw [show guess tr = 1/(r:ℝ) from if_neg win,exactv]
      simp

#print axioms comparison
end
end Paper01.GapEndLowerFinite
