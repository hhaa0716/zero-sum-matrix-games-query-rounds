import R5Param

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}

def timeBound (n : ℕ) (s q : ℝ) := (depth n q:ℝ)/exponentCost n s q

def attained (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s q C : ℝ) :=
  let r := minimum n D t s (n*q)
  IsLeast {R | admits n D t s R (n*q)} r ∧
  timeBound n s q ≤ 24576*r ∧ (r:ℝ) ≤ C*timeBound n s q ∧
  ∃ R, Path n D t s R (n*q) ∧ (R:ℝ) ≤ C*timeBound n s q

variable [NeZero n]

omit [NeZero n] in
theorem time_nn (n : ℕ) (s q : ℝ) : 0 ≤ timeBound n s q := by
  unfold timeBound exponentCost
  positivity

theorem attained.mono {C' : ℝ} (h : attained n D task s q C) (hC : C ≤ C') :
    attained n D task s q C' := by
  obtain ⟨l,lo,hi,R,path,hh⟩ := h
  have a := mul_le_mul_of_nonneg_right hC (time_nn n s q)
  exact ⟨l,lo,hi.trans a,R,path,hh.trans a⟩

theorem certify (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (he : 300 ≤ log (log n)) (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hq : threshold n task s ≤ q) (hq1 : q ≤ (n:ℝ)*s^2/1000)
    (upper : ∃ R, Path n D task s R (n*q) ∧ (R:ℝ) ≤ C*timeBound n s q) :
    attained n D task s q C := by
  obtain ⟨R,run,hR⟩ := upper
  obtain ⟨least,leB⟩ := Unified.attain (M:=fun r => admits n D task s r (n*q)) run.model
  refine ⟨least,?_,(Nat.cast_le.mpr leB).trans hR,R,run,hR⟩
  have opt : admits n D task s (minimum n D task s (n*q)) (n*q) := least.1
  obtain ⟨Ω,m,μ,hp,alg⟩ := opt
  let := m
  let := hp
  exact converseC hn hn6 he hs hs2 hq hq1 alg

omit [NeZero n] in
theorem bounded_q (hs : 0<s) (hs2 : s<1/2) (hq1 : q ≤ (n:ℝ)*s^2/1000) : q ≤ n := by
  have u : s^2 ≤ 1000 := by nlinarith
  linarith only [hq1,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n)]

omit [NeZero n] in
theorem generous (hn : 1200 ≤ log (n:ℝ)) (hn6 : 6 < (n:ℝ))
    (he : 300 ≤ log (log n)) (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hC : 1 ≤ C) (hq : C*threshold n task s ≤ q) :
    threshold n task s ≤ q := by
  have z := threshold_bound (task:=task) hn hn6 he hs hs2 le_rfl
  exact (le_mul_of_one_le_left (zero_le_one.trans z.1) hC).trans hq

def ready (n : ℕ) :=
  (10:ℝ)^20 ≤ log (n:ℝ) ∧ 6 < (n:ℝ) ∧ 300 ≤ log (log n) ∧
  ∀ [NeZero n], ∀ D s, 0<s → s<1 →
    ∃ R : ℕ, Complexity.Exact n D s R ((10:ℝ)^17*RangeProof.F n s) ∧ (R:ℝ) ≤ (10:ℝ)^10/s

theorem ready_event : ∀ᶠ n : ℕ in atTop, ready n := by
  have x : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [x.eventually (eventually_ge_atTop (10^20)),eventually_gt_atTop (6:ℕ),
    (tendsto_log_atTop.comp x).eventually (eventually_ge_atTop 300),Thin.full_upper]
      with n hn hn6 he thin
  exact ⟨hn,by exact_mod_cast hn6,he,thin⟩

/-- Pathwise upper and expected lower in all regimes except value
estimation below the strategy threshold at a small exponent. -/
theorem exterior (D : InputClass) (t : Task) (r : ready n)
    (hs : 2*log (log n)/log n ≤ s) (hs2 : s<1/2)
    (hq : threshold n t s ≤ q) (hq1 : q ≤ (n:ℝ)*s^2/1000)
    (budget : 64*s ≤ alpha n q ∨ (10:ℝ)^17*(RangeProof.F n s/n) ≤ q) :
    attained n D t s q (10^17) := by
  obtain ⟨hn,hn6,he,thin⟩ := r
  have h0 : 1200 ≤ log (n:ℝ) := by linarith
  have sp := (base_conditions h0 hs).1
  have qp : 0<q := zero_lt_one.trans_le (threshold_bound h0 hn6 he hs hs2 hq).1
  have qq := bounded_q sp hs2 hq1
  apply certify h0 hn6 he hs hs2 hq hq1
  by_cases b : 64*s ≤ alpha n q
  · obtain ⟨R,run,e⟩ := large_grid D t hn he hn6 hs (by linarith) qp qq b
    exact ⟨R,run,e.trans (mul_le_mul_of_nonneg_right (by norm_num) (time_nn n s q))⟩
  obtain ⟨R,run,e⟩ := near_grid D t (thin D s sp (by linarith)) sp qq (le_of_not_ge b)
    (budget.resolve_left b)
  exact ⟨R,run,e.trans (mul_le_mul_of_nonneg_right (by norm_num) (time_nn n s q))⟩

theorem theoremC_strategies :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task), (t=.gap ∨ t=.both) →
    ∀ s q : ℝ, 2*log (log n)/log n ≤ s → s<1/2 →
    (10:ℝ)^17 * (RangeProof.F n s/n) ≤ q → q ≤ (n:ℝ)*s^2/1000 →
    attained n D t s q (10^17) := by
  filter_upwards [ready_event] with n r
  intro _ D t tt s q hs hs2 hq hq1
  apply exterior D t r hs hs2 _ hq1 (Or.inr hq)
  apply generous (C:=10^17) (by linarith [r.1]) r.2.1 r.2.2.1 hs hs2 (by norm_num)
  rcases tt with rfl|rfl <;> exact hq

#print axioms certify
#print axioms exterior
#print axioms theoremC_strategies

end
end RoundBudget

