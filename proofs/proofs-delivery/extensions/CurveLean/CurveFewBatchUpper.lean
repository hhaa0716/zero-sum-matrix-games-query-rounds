import CurveJointMain

/-! The constants in the strict query budget are fixed before the dimension
and the cap b is then chosen anywhere in the entire few-batch range. -/
namespace Paper01.CurveFewBatch
open Filter MeasureTheory Adaptive PathCollision ValueQueryModel Upper Upper.IntervalSolver
open BinaryReduction.WholeWindow
noncomputable section

private theorem trivial_joint (n : ℕ) [NeZero n] {s : ℝ} (large : 1 ≤ s) :
    CurveJoint.Available n s 0 0 := by
  let p : Mix (Fin n) := ⟨Pi.single (0 : Fin n) 1, single_mem_stdSimplex ℝ _⟩
  let ask : Unit → Rule (Cell n) ℚ := fun _ _ _ => []
  let out : Unit → Transcript (Cell n) ℚ → Output .both n := fun _ _ =>
    (midpoint (initial p p), OutputMatch.lowerModelStrategy p, OutputMatch.lowerModelStrategy p)
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,ask,out,?_⟩
  intro A hA
  have bounded (i j : Fin n) : ((A i j:ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := allowed_bounded hA i j
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have both := output_guarantee (sound_initial bounded p p)
    (show width (initial p p) ≤ s by simpa [width,initial] using large)
  have cost (z : Unit) : queryCount (observe ask 0 A z) ≤ 0 := by rfl
  have all : {z | Good A s .both (out z (observe ask 0 A z))} = Set.univ :=
    Set.eq_univ_of_forall (fun _ => ⟨both.2,both.1⟩)
  refine ⟨cost,BinaryReduction.CrossOriginalModel.performance_of_pathwise _ ask 0 A 0 _ cost ?_⟩
  rw [all]
  norm_num [Measure.real]

theorem joint_upper (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ), 1 ≤ b →
      (b:ℝ) ≤ Real.log n / (128 * Real.log (Real.log n)) →
      ∃ R Q : ℕ, CurveJoint.Available n (2050/(b:ℝ)) R Q ∧ R ≤ b ∧
        (Q:ℝ) ≤ C*n*(Real.log n)^3 := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim' := Real.tendsto_log_atTop.comp lim
  filter_upwards [CurveJoint.uniform,lim.eventually_gt_atTop 0,
    lim'.eventually_ge_atTop 1,lim'.eventually_ge_atTop (6150/C)] with n solve hx hy cost
  let x := Real.log (n:ℝ)
  let y := Real.log x
  change 0 < x at hx
  change 1 ≤ y at hy
  change 6150/C ≤ y at cost
  intro _ b hb cap
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  by_cases many : 2050 ≤ (b:ℝ)
  · have s1 : 2050/(b:ℝ) ≤ 1 := (div_le_one bp).mpr many
    obtain ⟨R,Q,alg,hr,hq⟩ := solve _ (div_pos (by norm_num) bp) s1
    refine ⟨R,Q,alg,?_,?_⟩
    · rw [div_div_eq_mul_div] at hr
      exact_mod_cast (show (R:ℝ) ≤ b by linarith)
    · have y0 : 0 < y := by linarith
      have cap' := (le_div_iff₀ (show 0 < 128*y by positivity)).mp cap
      have byx : (b:ℝ)*y ≤ x := by nlinarith only [cap',mul_pos bp y0]
      have bx : (b:ℝ) ≤ x := (le_mul_of_one_le_right bp.le hy).trans byx
      have bq : 6150*(b:ℝ)^2 ≤ C*x^2 := by
        calc
          _ ≤ C*y*(b:ℝ)^2 := by gcongr; simpa [mul_comm] using (div_le_iff₀ hC).mp cost
          _ = C*((b:ℝ)*y)*b := by ring
          _ ≤ C*x*x := by gcongr
          _ = _ := by ring
      have qle := hq.trans (min_le_right _ _)
      change (Q:ℝ) ≤ 6150*(n:ℝ)*x/(2050/(b:ℝ))^2 at qle
      change (Q:ℝ) ≤ C*(n:ℝ)*x^3
      calc
        _ ≤ 6150*(n:ℝ)*x*(b:ℝ)^2/2050^2 := by
          rw [div_pow,div_div_eq_mul_div] at qle; exact qle
        _ ≤ 6150*(n:ℝ)*x*(b:ℝ)^2 := by
          apply div_le_self (by positivity); norm_num
        _ = ((n:ℝ)*x)*(6150*(b:ℝ)^2) := by ring
        _ ≤ ((n:ℝ)*x)*(C*x^2) := by gcongr
        _ = _ := by ring
  · have s1 : 1 ≤ 2050/(b:ℝ) := (le_div_iff₀ bp).mpr (by linarith)
    refine ⟨0,0,trivial_joint n s1,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero]
    change (0:ℝ) ≤ C*(n:ℝ)*x^3
    positivity

#print axioms joint_upper
end
end Paper01.CurveFewBatch
