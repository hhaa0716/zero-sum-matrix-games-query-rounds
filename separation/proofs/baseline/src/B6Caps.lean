import B6Transfer
import B6Time

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
theorem everything (D : InputClass)  (hs : 0<s) :
    Exact n D s 1 ((n:ℝ)^2) := by
  let pl := fun (_ : Raw n) (_ : ℕ) => (Finset.univ : Finset (Cell n)).toList
  have c : Causal (fun _ => True) pl exactState 1 := by
    constructor
    · intros;rfl
    · intro A B _ _ h
      exact congrArg exactState (funext fun i => h 0 (by omega) i (by simp [pl]))
  let C := cached pl
  let query := queryRule (fun _ => True) C
  let output := readOutput (exactState (fun _ => 0)) (fun _ => True) C exactState 1
  let m : MeasurableSpace Unit := ⊤
  let sg : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  refine ⟨Unit,inferInstance,m,Measure.dirac (),inferInstance,sg,fun _ => query,
    fun _ tr => pack .both (output tr),?_⟩
  intro A hA
  let B : Raw n := fun p => A p.1 p.2
  let tr := run query (fun _ => B) 1
  constructor
  · intro w
    have a : (addresses tr).card = queryCount tr := Unified.distinct c B trivial
    refine ⟨a,?_⟩
    change (queryCount tr:ℝ) ≤ _
    rw [← a]
    exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans_eq (by simp [Cell,pow_two])
  have y : output tr = exactState B := compiled_output (cached_causal c) B trivial _
  let g := Batch2.restricted (fun j i => read B i j)
  have a : sound (read B) (exactState B) := ⟨g.low,g.high⟩
  have b : width (exactState B) ≤ s := by simp [exactState,width,hs.le]
  have win : Good A s .both (pack .both (output tr)) := by
    rw [y]
    exact packGood _ _ _ (output_guarantee a b)
  change 3/4 ≤ (Measure.dirac ()).real { _w : Unit | Good A s .both (pack .both (output tr)) }
  simp [win]
  norm_num


theorem Exact.more {R : ℕ} {q : ℝ} (x : Exact n D s R Q) (h : Q≤q) : Exact n D s R q := by
  obtain ⟨Ω,fi,m,μ,prob,sg,ask,out,ok⟩ := x
  exact ⟨Ω,fi,m,μ,prob,sg,ask,out,fun A hA =>
    ⟨fun w => ⟨((ok A hA).1 w).1,((ok A hA).1 w).2.trans h⟩,(ok A hA).2⟩⟩

theorem scales {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ ∀ s : ℝ, 0<s → s ≤ (n:ℝ)^(-β) →
      let r := s^((2:ℝ)/3)
      0<r ∧ r≤1 ∧ r^3=s^2 ∧ r*log n ≤ 1 ∧ s*log n ≤ r ∧ s<1 := by
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually (eventually_ge_atTop 1),
    Matched.dominates (show 0 < β/3 by linarith) (show (0:ℝ)<1 by norm_num),
    eventually_ge_atTop (2:ℕ)] with k hk h k2
  refine ⟨hk,?_⟩
  intro s hs hb
  have a : (1:ℝ)<k := by exact_mod_cast k2
  have p : (0:ℝ)<k := by linarith
  have sl := hb.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg a (by linarith))
  let u := s^((1:ℝ)/3)
  have up : 0<u := Real.rpow_pos_of_pos hs _
  have ul : u ≤ 1 := Real.rpow_le_one hs.le sl.le (by norm_num)
  have le : u ≤ ((k:ℝ)^(β/3))⁻¹ := by
    rw [← Real.rpow_neg p.le,show -(β/3) = -β*(1/3) by ring,Real.rpow_mul p.le]
    exact Real.rpow_le_rpow hs.le hb (by norm_num)
  have l : u*log k ≤ 1 := by
    apply le_trans (mul_le_mul le (show log k ≤ (k:ℝ)^(β/3) by linarith)
      (by linarith) (by positivity))
    exact le_of_eq (inv_mul_cancel₀ (by positivity))
  have eq : u^3=s := by
    unfold u;rw [← Real.rpow_mul_natCast hs.le];norm_num
  have eq2 : s^((2:ℝ)/3) = u^2 := by
    unfold u;rw [← Real.rpow_mul_natCast hs.le];congr 1;push_cast;ring
  dsimp only
  rw [eq2]
  refine ⟨by positivity,by nlinarith,by rw [← pow_mul,mul_comm, pow_mul,eq],?_,?_,sl⟩
  · exact (mul_le_mul_of_nonneg_right (show u^2 ≤ u by nlinarith)
      (show 0 ≤ log k by linarith)).trans l
  · rw [← eq];linarith [mul_le_mul_of_nonneg_left l (sq_nonneg u)]

omit [NeZero n] in
theorem budget {T B : ℕ} {r : ℝ} (hb : 0<B) (h : 3*(B:ℝ) ≤ T)
    (size : (T:ℝ)*r ≤ 200000*B*log n) (hr : 0<r) :
    ((2*Batch2.cap T B:ℕ):ℝ)*r ≤ 25600000*log n ∧
    (↑(min (n^2) (6*n*B*Batch2.cap T B)) : ℝ) ≤ 384*n*T := by
  have bp : (0:ℝ) < B := by exact_mod_cast hb
  have m : (Batch2.cap T B:ℝ)*B ≤ 64*T := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)/B by positivity)
    have e' : (↑⌈(T:ℝ)/B⌉₊:ℝ)-1 < T/B := by linarith
    unfold Batch2.cap
    push_cast
    linarith [(lt_div_iff₀ bp).mp e']
  constructor
  · push_cast
    apply le_of_mul_le_mul_right _ bp
    linarith [mul_le_mul_of_nonneg_right m hr.le]
  · push_cast
    apply (min_le_right ..).trans
    linarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg n)]

#print axioms everything
#print axioms scales
#print axioms budget
end
end Complexity

