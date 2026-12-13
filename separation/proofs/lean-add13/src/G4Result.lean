import G4Explore
import G4Window
import G4Public
import G4Dirac

/-! One target time, general real feedback. Kernels are allowed to
    depend on the full public history and the current sampled action.
    Time b means b completed observations, then play the proposed pair. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
open Real Filter
open scoped Classical
noncomputable section
variable {n b : ℕ} [NeZero n] {s ρ : ℝ}

open MeasureTheory

def KernelOK (K : Past n → Cell n → Measure ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {h : X → Past n}, Hist h → ∀ (c : Cell n)
    (S : Set ℝ), MeasurableSet S → Measurable (fun x => K (h x) c S)

def achieves (n : ℕ) [NeZero n] (s ρ : ℝ) (b : ℕ) : Prop :=
  ∃ alg : Strategy n, Public alg ∧
    ∀ M : Loss n, (∀ i j, |M i j| ≤ 1) → ∀ K, KernelOK K → Valid M K →
      1-ρ ≤ rawScore alg M s K b []

def rounds (n : ℕ) [NeZero n] (s ρ : ℝ) : ℕ := sInf {b | achieves n s ρ b}

theorem restrict_sign (good : achieves n s ρ b) : reaches n s ρ b := by
  obtain ⟨alg,_,ok⟩ := good
  refine ⟨alg,fun M hm => ?_⟩
  have eq (t : ℕ) (h : Past n) :
      rawScore alg M s (signKernel M) t h = scoreSign alg M s t h := by
    induction t generalizing h with
    | zero => rfl
    | succ t ih =>
      rw [rawScore,scoreSign]
      apply congrArg (E (move (alg h)))
      funext c
      rw [signKernel,twoSigns_int (hm c.1 c.2)]
      simp only [ih]
  rw [←eq]
  refine ok M hm _ ?_ (valid_sign M hm)
  intro X mx h _ c S _
  exact measurable_const

theorem from_sign (hn : 2 ≤ n) (good : reaches n s ρ b) : achieves n s ρ (2*b) := by
  obtain ⟨alg,win⟩ := good
  refine ⟨expandedAlg hn alg,public_expansion hn alg,fun M hm K _ hk => ?_⟩
  rw [expanded_at hn alg M s K hk b [] [] rfl]
  exact win M hm

theorem attainable (hn : 3 ≤ n) (hs : 0<s) (hu : s<1/2) (hp : 0<ρ) (hr : ρ≤1/3) :
    achieves n s ρ (rounds n s ρ) ∧
      (rounds n s ρ:ℝ) ≤ 6000*(n:ℝ)/s^2 * (log n + log (1/ρ)) := by
  obtain ⟨b,g,bd⟩ := sign_upper hn hs hu hp hr
  have mem : 2*b ∈ {t | achieves n s ρ t} := from_sign (by omega) g
  refine ⟨Nat.sInf_mem ⟨_,mem⟩,?_⟩
  have z : (rounds n s ρ:ℝ) ≤ ((2*b:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sInf_le mem)
  push_cast at z
  exact z.trans ((mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- A uniform one-sided result including the fine-accuracy regime. -/
theorem all_lower {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s ρ : ℝ),
    0 < s → s ≤ s0 → 0 < ρ → ρ ≤ 1/3 →
    c * (n*Thin.paperF n s + (n:ℝ)/s^2*log (1/ρ)) ≤ (rounds n s ρ:ℝ) := by
  obtain ⟨c,hc,f⟩ := direct_lower h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [f,eventually_ge_atTop (3:ℕ)] with k g hk
  intro nz a δ ha hu hd hr
  exact g a δ _ ha hu hd hr (restrict_sign (attainable hk ha (hu.trans_lt h1) hd hr).1)

theorem polynomial {s0 α β : ℝ} (h0 : 0<s0) (h1 : s0<1/2)
    (hb : 0<β) (hba : β≤α) (hu : α<1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s ρ : ℝ),
    0 < s → s ≤ s0 → 0 < ρ → ρ ≤ 1/3 →
    (n:ℝ)^(-α)/2 ≤ s → s ≤ (n:ℝ)^(-β) →
    c * target n s ρ ≤ (rounds n s ρ:ℝ) ∧ (rounds n s ρ:ℝ) ≤ C * target n s ρ := by
  obtain ⟨c,hc,f⟩ := window_lower h0 h1 (hb.trans_le hba) hu
  refine ⟨c,6000/β,hc,by positivity,?_⟩
  filter_upwards [f,eventually_ge_atTop (4:ℕ)] with k g hk
  intro nz a δ ha hs hd hr hf hg
  obtain ⟨ok,bd⟩ := attainable (show 3≤k by omega) ha (hs.trans_lt h1) hd hr
  refine ⟨g a δ _ ha hs hd hr hf (restrict_sign ok),?_⟩
  have est := compare_cost hk ha hd hr hb (hba.trans_lt hu) hg
  apply bd.trans
  convert mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

theorem high_confidence (hn : 100 ≤ n) (hs : 0<s) (hu : s<1/2)
    (hp : 0<ρ) (hr : ρ≤1/3) (tiny : ρ ≤ 1/(n:ℝ)) :
    (1/30) * target n s ρ ≤ (rounds n s ρ:ℝ) ∧
    (rounds n s ρ:ℝ) ≤ 12000 * target n s ρ := by
  obtain ⟨ok,bd⟩ := attainable (show 3≤n by omega) hs hu hp hr
  have l := sign_conf hn hs hu hp hr (restrict_sign ok)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hl : log n ≤ log (1/ρ) := log_le_log hn0
    ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact (le_div_iff₀ hn0).mp tiny))
  have a := log_nonneg hn'
  have x : 0 ≤ log (1+log n/s^2) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have y := mul_le_mul_of_nonneg_left ((min_le_left (log n) (log (1+log n/s^2))).trans hl)
    (show 0≤(n:ℝ)/s^2 by positivity)
  have z := mul_nonneg (show 0≤(n:ℝ)/s^2 by positivity) (le_min a x)
  have w := mul_le_mul_of_nonneg_left hl (show 0≤(n:ℝ)/s^2 by positivity)
  unfold target
  constructor
  · linarith only [l,y]
  · simp only [div_eq_mul_inv] at bd z w ⊢
    linarith only [bd,z,w]

#print axioms restrict_sign
#print axioms from_sign
#print axioms attainable
#print axioms all_lower
#print axioms polynomial
#print axioms high_confidence
end
end Review.Manuscript.Observed
