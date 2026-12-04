import GapEndPhaseManyCore
import GapEndPhasePotential

/-! A potential tail holds up to the public phase cap. Its union with
unfinished play is bounded using the same phase kernel and start state. -/
namespace Paper01.GapEndPhaseConfidence
noncomputable section
open GapEnd GapEndPhaseRun GapEndPhaseMany GapEndPhasePotential
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem many_add (A : Board n) (t : ℝ) (T m B H : ℕ) (f g : Hist n → ℝ)
    (h : Hist n) :
    many A t T m B H (fun u => f u + g u) h =
      many A t T m B H f h + many A t T m B H g h := by
  induction H generalizing h with
  | zero => rfl
  | succ H ih =>
    simp only [many_succ, ih, phase_add]

theorem many_const (A : Board n) (t : ℝ) (T m B H : ℕ) (c : ℝ) (h : Hist n) :
    many A t T m B H (fun _ => c) h = c := by
  induction H generalizing h with
  | zero => rfl
  | succ H ih => simp only [many_succ, ih, phase_const]

theorem many_phi (A : Board n) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (T m B H : ℕ) (h : Hist n) :
    many A t T m B H (phi A t) h ≤ phi A t h := by
  apply GapEndManyBound.super _ (kernel_mono A ht ht' (fun i j => (hA i j).1) T m B)
  intro s
  simpa only [kernel,List.nil_append] using phase_phi A ht ht' hA s T m B []

theorem many_markov (A : Board n) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (T m B H : ℕ) (h : Hist n)
    {c : ℝ} (hc : 0 < c) :
    many A t T m B H (fun u => if c < phi A t u then 1 else 0) h ≤
      c⁻¹ * phi A t h := by
  have hm := kernel_mono A ht ht' (fun i j => (hA i j).1) T m B
  calc
    _ ≤ many A t T m B H (fun u => c⁻¹ * phi A t u) h :=
      many_mono A ht ht' (fun i j => (hA i j).1) T m B H _ _
        (fun u => threshold_indicator A t u hc) h
    _ ≤ _ := by
      apply GapEndManyBound.super _ hm
      intro s
      unfold kernel
      rw [phase_scale A t s T m c⁻¹ (fun z => phi A t (z ++ s))]
      simpa only [List.nil_append] using mul_le_mul_of_nonneg_left
        (phase_phi A ht ht' hA s T m B []) (inv_nonneg.mpr hc.le)

theorem failure (A : Board n) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (T m B H : ℕ) {ε c : ℝ} (hc : 0<c)
    (unfinished : many A t T m B H (fun h => if h.length<T then 1 else 0) [] ≤ ε) :
    many A t T m B H
      (fun h => if h.length<T ∨ c < phi A t h then 1 else 0) [] ≤ ε+c⁻¹*(n:ℝ)^2 := by
  let u := fun h : Hist n => if h.length<T then (1:ℝ) else 0
  let p := fun h : Hist n => if c < phi A t h then (1:ℝ) else 0
  calc
    _ ≤ many A t T m B H (fun h => u h + p h) [] := by
      apply many_mono A ht ht' (fun i j => (hA i j).1)
      intro h
      by_cases h₁ : h.length<T <;> by_cases h₂ : c<phi A t h <;> norm_num [u,p,h₁,h₂]
    _ = _ := many_add A t T m B H u p []
    _ ≤ _ := add_le_add unfinished (by simpa [p,phi_nil] using many_markov A ht ht' hA T m B H [] hc)

/-- Terminal mass with enough accepted steps and a good potential.
The final threshold is compared inclusively on the successful event. -/
theorem confidence (A : Board n) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hA : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) (T m B H : ℕ) {ε : ℝ}
    (unfinished : many A t T m B H (fun h => if h.length<T then 1 else 0) [] ≤ ε) :
    1-ε-1/12 ≤ many A t T m B H
      (fun h => if T≤h.length ∧ phi A t h ≤ 12*(n:ℝ)^2 then 1 else 0) [] := by
  let c : ℝ := 12*(n:ℝ)^2
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : 0 < c := by dsimp [c]; positivity
  have cancel : c⁻¹*(n:ℝ)^2 = 1/12 := by
    dsimp [c]
    field_simp [hn.ne']
  let b := fun h : Hist n => if h.length<T ∨ c<phi A t h then (1:ℝ) else 0
  let g := fun h : Hist n => if T≤h.length ∧ phi A t h ≤ c then (1:ℝ) else 0
  have part : (fun h => b h + g h) = (fun _ => (1:ℝ)) := by
    funext h
    by_cases hs : h.length<T
    · simp [b,g,hs,not_le.mpr hs]
    · by_cases hp : c<phi A t h
      · simp [b,g,hs,hp,not_le.mpr hp]
      · simp [b,g,hs,hp,le_of_not_gt hs,le_of_not_gt hp]
  have both := many_add A t T m B H b g []
  rw [part,many_const] at both
  have bound : many A t T m B H b [] ≤ ε+1/12 := by
    rw [← cancel]
    exact failure A ht ht' hA T m B H hc unfinished
  change 1-ε-1/12 ≤ many A t T m B H g []
  linarith only [both,bound]

#print axioms many_phi
#print axioms confidence
end
end Paper01.GapEndPhaseConfidence
