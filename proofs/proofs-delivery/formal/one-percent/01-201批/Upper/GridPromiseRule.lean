import GridIsolated
import GridMasses
import GridStreamCompiler

/-! The grid-isolation promise concerns only the value of the full input.
No promise about any restricted game, matrix rank, support, or denominator
is used. The random tape distribution and the paid queries are as in paper
01. The theorem returns a value estimate. -/
namespace BinaryReduction.GridPromiseRule

open Paper01.Adaptive Paper01.Upper.IntervalSolver Paper01.GridRigidity
open CrossParameters CrossMain GridDecoder
noncomputable section

def scale (K : ℕ) (η : ℝ) : ℝ :=
  min (1/(K:ℝ)) (min (1/(K:ℝ)) η / (2*((3*(K:ℝ)+1)*((K:ℝ)+1))))

theorem scale_spec {K : ℕ} (hK : 0<K) {η : ℝ} (hη : 0<η) :
    let u := scale K η
    0<u ∧ u≤1 ∧ u≤1/(K:ℝ) ∧
      radius K (delta u) < 1/(K:ℝ) ∧ radius K (delta u) < η := by
  let C := (3*(K:ℝ)+1)*((K:ℝ)+1)
  let t := min (1/(K:ℝ)) η
  let u := scale K η
  have kpos : (0:ℝ)<K := by exact_mod_cast hK
  have k1 : (1:ℝ)≤K := by exact_mod_cast hK
  have Cpos : 0<C := by dsimp [C]; positivity
  have tpos : 0<t := lt_min (by positivity) hη
  have upos : 0<u := lt_min (by positivity) (div_pos tpos (by positivity : 0<2*C))
  have tiny : u≤t/(2*C) := min_le_right ..
  have uk : u≤1/(K:ℝ) := min_le_left ..
  have delta_lo : delta u ≤ u := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+u))).2
    nlinarith [sq_nonneg u]
  have rad : radius K (delta u) < t := by
    change C*delta u < t
    have p := mul_le_mul_of_nonneg_left delta_lo Cpos.le
    have q := (le_div_iff₀ (by positivity : 0<2*C)).1 tiny
    nlinarith
  refine ⟨upos, uk.trans ?_, uk, rad.trans_le (min_le_left ..), rad.trans_le (min_le_right ..)⟩
  exact (div_le_iff₀ kpos).mpr (by simpa using k1)

/-- Original-model fixed-horizon rule. Its resources hold on every path.
Each bounded rational matrix satisfying the full-value promise receives
the specified success probability and the closed 1/(2K) error guarantee. -/
theorem complete (n : ℕ) [NeZero n] (K : ℕ) (hK : 0<K) (η : ℝ) (hη : 0<η) :
    let u := scale K η
    ∃ (ask : Seed n u → Rule (Cell n) ℚ) (read : Seed n u → Transcript (Cell n) ℚ → ℝ),
    (Q n u : ℝ) ≤ 30000*n*Real.log (2*(n:ℝ))^2/u^5 ∧
    ∀ A : Matrix n, (∀ i j, A i j ∈ Set.Icc (0:ℚ) 1) →
      GridDecoder.Promised K η (gameValue (fun i j => (A i j : ℝ))) →
      (∀ z : Seed n u, let tr := run (ask z) (fun _ p => A p.1 p.2) (2*K+1)
        tr.length=2*K+1 ∧ queryCount tr ≤ Q n u) ∧
      (2/3:ℝ) ≤ (CrossCoins.law n (m n u)).real {z |
        |read z (run (ask z) (fun _ p => A p.1 p.2) (2*K+1))
          - gameValue (fun i j => (A i j : ℝ))| ≤ (1/(K:ℝ))/2} := by
  let u := scale K η
  obtain ⟨hu,hu1,huk,hs,he⟩ := scale_spec hK hη
  let report (w : Fin (K+1) → ℝ) := GridDecoder.decode w (delta u) η
  refine ⟨queryRule hu,GridStreamCompiler.read hu report,query_bound n
    (Nat.pos_of_ne_zero (NeZero.ne n)) u hu hu1,?_⟩
  intro A bounds promise
  apply GridStreamCompiler.compiled hK hu huk report A
    (fun z => |z-gameValue (fun i j => (A i j : ℝ))| ≤ (1/(K:ℝ))/2)
  intro r c
  let a : CrossPlan.Oracle n := fun p => A p.1 p.2
  have eq : CrossPlan.pay a = fun i j => (A i j : ℝ) :=
    CrossPlan.pay_eq a (fun p => bounds p.1 p.2)
  let inst : NeZero (m n u) := ⟨(m_pos (Nat.pos_of_ne_zero (NeZero.ne n)) u).ne'⟩
  have masses := GridMasses.ideal_mass_bounds (T:=K+1) (CrossPlan.pay a)
    (CrossPlan.pay_range a) (delta_pos hu) r c
  change |GridDecoder.decode (fun t => (CrossPlan.stream (delta_pos hu) r c a K t).w)
    (delta u) η-gameValue (fun i j => (A i j : ℝ))| ≤ (1/(K:ℝ))/2
  rw [← eq] at promise ⊢
  exact GridDecoder.decode_sound hK (delta_pos hu).le hs he ⟨masses.1,masses.2.2⟩ promise

theorem fixed_nearlinear (K : ℕ) (hK : 0<K) (η : ℝ) (hη : 0<η) :
    Paper01.NearModel.NearLinear (fun n => (Q n (scale K η):ℝ)) :=
  nearlinear_budget _ (scale_spec hK hη).1 (scale_spec hK hη).2.1

#print axioms complete
#print axioms fixed_nearlinear
end
end BinaryReduction.GridPromiseRule
