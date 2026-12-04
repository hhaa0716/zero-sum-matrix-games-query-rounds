import PivotOriginal
import RankCheck.Grid

/-! Appendix J.6. Hidden real low rank and a known denominator are promises on the
input. The query rule itself is selected from the dimension and the public rank
bound, before receiving any answers. -/
namespace RankCheck.OriginalGrid
open Paper01.Adaptive Paper01.Upper.IntervalSolver RankCheck.PivotAlgorithm
open RankCheck.OriginalBatch RankCheck.OriginalPivot

private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Decoder (n : ℕ) := Transcript (Cell n) ℚ → Output (Fin n) (Fin n)
abbrev realPayoff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j : ℝ)

private def jointBill {n : ℕ} [NeZero n] (ask : Rule (Cell n) ℚ) (decode : Decoder n)
    (b q : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
   let t := run ask (fun _ c => A c.1 c.2) b
   let o := decode t
   fullGap (realPayoff A) o.row o.col ≤ 0 ∧ o.estimate = gameValue (realPayoff A) ∧ queryCount t ≤ q

/-- The full-read alternative spends exactly one nonempty batch. Any extra
publicly scheduled batches carry no queries. -/
private theorem full_read (n b : ℕ) [NeZero n] (hb : 1 ≤ b) :
    ∃ (ask : Rule (Cell n) ℚ) (decode : Decoder n),
    ∀ A : Matrix (Fin n) (Fin n) ℚ, jointBill ask decode b (n*n) A := by
  classical
  let S : Solver (Fin n) (Fin n) := sparseSolver
  let p : Plan (Cell n) (Output (Fin n) (Fin n)) :=
    .batch Finset.univ fun answers => .done (S.solve (fun i j => answers (i,j)))
  let M := machine (S.solve 0) p
  let N := convertAnswers M (fun q : ℚ => (q : ℝ))
  refine ⟨rule N, decoder N, ?_⟩
  intro A
  let Aq := fun c : Cell n => A c.1 c.2
  let Ar := fun c : Cell n => realPayoff A c.1 c.2
  have hmask : mask Finset.univ Ar = Ar := by ext a; simp [mask]
  have exo : (execute Ar p).output = S.solve (realPayoff A) := by simp [p, execute, hmask, Ar]
  have exr : (execute Ar p).rounds ≤ b := by simpa [p, execute] using hb
  have exc : (execute Ar p).cost = n*n := by simp [p, execute, Cell]
  have ⟨hp,hq⟩ := padded_run Ar (S.solve 0) p b exr
  have dout : decoder N (run (rule N) (fun _ => Aq) b) = S.solve (realPayoff A) := by
    rw [decoder_run]
    change M.decode (state (convertAnswers M _) Aq _) = _
    rw [convert_state]
    exact hp.trans exo
  have bill : queryCount (run (rule N) (fun _ => Aq) b) = n*n := by
    rw [queryCount_run]
    exact (convert_work M _ Aq _).trans (hq.trans exc)
  have cert := S.certificate (realPayoff A)
  let o := S.solve (realPayoff A)
  have lo : lower (realPayoff A) o.row o.estimate := cert.2
  have hi : upper (realPayoff A) o.col o.estimate := by
    intro i
    simpa only [mean, mul_comm] using cert.1 i
  let w : Paper01.Upper.IntervalSolver.State (Fin n) (Fin n) :=
    ⟨o.estimate, o.estimate, o.row, o.col⟩
  have hgap := output_guarantee (A := realPayoff A) (b := w) (s := 0) ⟨lo, hi⟩
    (by simp [width, w])
  have v := bounds_value lo hi
  change fullGap (realPayoff A) (decoder N (run (rule N) (fun _ => Aq) b)).row _ ≤ 0 ∧
    (decoder N (run (rule N) (fun _ => Aq) b)).estimate = _ ∧
    queryCount (run (rule N) (fun _ => Aq) b) ≤ n*n
  rw [dout, bill]
  exact ⟨hgap.1, le_antisymm v.1 v.2, le_rfl⟩

/-- Finite paid version of the pivot algorithm, including the full-read cap. -/
theorem joint_rank_capped (n d : ℕ) [NeZero n] (hd : 0 < d) :
    ∃ (ask : Rule (Fin n × Fin n) ℚ)
      (decode : Transcript (Fin n × Fin n) ℚ → Output (Fin n) (Fin n)),
      ∀ A : Matrix (Fin n) (Fin n) ℚ, (realPayoff A).rank ≤ d →
        let tr := run ask (fun _ c => A c.1 c.2) (2*d)
        let o := decode tr
        fullGap (realPayoff A) o.row o.col ≤ 0 ∧ o.estimate = gameValue (realPayoff A) ∧
          queryCount tr ≤ min (n*n) (2*n*d*(d+2)) := by
  by_cases h : n*n ≤ 2*n*d*(d+2)
  · obtain ⟨ask, decode, ok⟩ := full_read n (2*d) (by omega)
    exact ⟨ask, decode, fun A _ => by simpa only [min_eq_left h, jointBill] using ok A⟩
  · obtain ⟨ask, decode, ok⟩ := joint_end_to_end n d
    exact ⟨ask, decode, fun A hA => by simpa only [min_eq_right (le_of_not_ge h)] using ok A hA⟩

private theorem entry_bound {n h : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hh : 0 < h)
    (hg : ∀ i j, ∃ a : Fin (h+1), (A i j : ℝ) = (a.val : ℝ)/h) :
    ∀ i j, |(realPayoff A) i j| ≤ 1 := by
  intro i j
  obtain ⟨a, heq⟩ := hg i j
  change |(A i j : ℝ)| ≤ 1
  rw [heq, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by exact_mod_cast hh : 0 < (h:ℝ))).2
  have hnum : a.val ≤ h := by omega
  simpa using (show (a.val:ℝ) ≤ h by exact_mod_cast hnum)

/-- A hidden witness is existential and may depend on the input, while neither
the rule nor the joint decoder depends on it. The algorithm returns an exact
joint solution in 8r batches in the high-accuracy branch. -/
theorem high_precision (n h r : ℕ) [NeZero n] (hh : 0 < h) (hr : 0 < r) (s : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hscale : (h:ℝ)^4*(r:ℝ)^2*s^3 ≤ 1) :
    ∃ (ask : Rule (Fin n × Fin n) ℚ)
      (decode : Transcript (Fin n × Fin n) ℚ → Output (Fin n) (Fin n)),
    ∀ A : Matrix (Fin n) (Fin n) ℚ,
      (∀ i j, ∃ a : Fin (h+1), (A i j : ℝ) = (a.val : ℝ)/h) →
      (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ r ∧ ∀ i j, |(A i j:ℝ) - B i j| ≤ s/20) →
      let tr := run ask (fun _ c => A c.1 c.2) (8*r)
      let o := decode tr
      fullGap (realPayoff A) o.row o.col ≤ 0 ∧ o.estimate = gameValue (realPayoff A) ∧
        queryCount tr ≤ min (n*n) (8*n*r*(4*r+2)) := by
  obtain ⟨ask, decode, ok⟩ := joint_rank_capped n (4*r) (by omega)
  refine ⟨ask, decode, ?_⟩
  intro A hg hB
  obtain ⟨B, hrank, herr⟩ := hB
  have ha := entry_bound A hh hg
  have rankBound := Grid.rank_lt_four_mul h r hh hr (realPayoff A) B hs hs1
    (Grid.onGrid_of_finite_grid hh _ hg) ha herr hrank hscale
  simpa only [show 2*(4*r) = 8*r by ring, show 2*n*(4*r) = 8*n*r by ring]
    using ok A rankBound.le




/-- At logarithmic precision the pivot solution is exact, uniformly over all
admissible denominators and ranks. Its bill also obeys every fixed strict
budget coefficient when r ≤ log n; all cutoffs precede h, r and the input.
This is the small-r branch of the logarithmic-precision upper bound. -/
theorem log_precision (c C : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (hc : 2 < (K : ℝ)*c) (hC : 0 < C) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (h r : ℕ), 0 < h → 0 < r →
      (h:ℝ)^2*r ≤ (Real.log n)^(2-c) →
      ∃ (ask : Rule (Fin n × Fin n) ℚ)
        (decode : Transcript (Fin n × Fin n) ℚ → Output (Fin n) (Fin n)),
      ∀ A : Matrix (Fin n) (Fin n) ℚ,
        (∀ i j, ∃ a : Fin (h+1), (A i j : ℝ) = (a.val : ℝ)/h) →
        (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ r ∧
          ∀ i j, |(A i j:ℝ) - B i j| ≤ 1/(20*Real.log n)) →
        let tr := run ask (fun _ a => A a.1 a.2) (2*(K*r))
        let o := decode tr
        fullGap (realPayoff A) o.row o.col ≤ 0 ∧ o.estimate = gameValue (realPayoff A) ∧
        queryCount tr ≤ min (n*n) (2*n*(K*r)*(K*r+2)) ∧
        ((r:ℝ) ≤ Real.log n → (queryCount tr : ℝ) ≤ C*n*(Real.log n)^3) := by
  have tendlog : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have good := tendlog.eventually (Grid.eventually_rank_lt_mul_all c K hK hc)
  have big := tendlog.eventually_ge_atTop (2*(K:ℝ)*((K:ℝ)+2)/C)
  have positive := tendlog.eventually_ge_atTop (1:ℝ)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((good.and big).and positive)
  refine ⟨N, ?_⟩
  intro n _ hn h r hh hr scale
  obtain ⟨⟨g,b⟩,hx⟩ := hN n hn
  change 2*(K:ℝ)*((K:ℝ)+2)/C ≤ Real.log n at b
  change (1:ℝ) ≤ Real.log n at hx
  obtain ⟨ask, decode, ok⟩ := joint_rank_capped n (K*r) (by positivity)
  refine ⟨ask, decode, ?_⟩
  intro A hg hB
  obtain ⟨B, hrank, herr⟩ := hB
  have rankBound := g n n h r hh hr scale (realPayoff A) B
    (Grid.onGrid_of_finite_grid hh _ hg) (entry_bound A hh hg) herr hrank
  obtain ⟨hgap, hval, hbill⟩ := ok A rankBound.le
  refine ⟨hgap, hval, hbill, ?_⟩
  intro hrs
  have natural := hbill.trans (min_le_right _ _)
  have realBill :
      ((queryCount (run ask (fun _ a => A a.1 a.2) (2*(K*r)))):ℝ) ≤
        2*(n:ℝ)*((K:ℝ)*r)*((K:ℝ)*r+2) := by exact_mod_cast natural
  have e₂ : (K:ℝ)*r+2 ≤ ((K:ℝ)+2)*Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg K)]
  have b' := (div_le_iff₀ hC).1 b
  apply realBill.trans
  calc
    _ ≤ 2*(n:ℝ)*((K:ℝ)*Real.log n)*(((K:ℝ)+2)*Real.log n) := by
      apply mul_le_mul _ e₂ (by positivity) (by positivity)
      gcongr
    _ = (2*(K:ℝ)*((K:ℝ)+2))*((n:ℝ)*(Real.log n)^2) := by ring
    _ ≤ (Real.log n*C)*((n:ℝ)*(Real.log n)^2) :=
      mul_le_mul_of_nonneg_right b' (by positivity)
    _ = C*n*(Real.log n)^3 := by ring

end RankCheck.OriginalGrid
