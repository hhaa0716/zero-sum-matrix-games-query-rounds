import GapEndPhaseManyCore
import GapEndPhaseRisk
import GapEndScore

/-! Incomplete histories have bounded progress. At each phase either
the progress increases by one or an event of conditional mass at most
exp(-m) occurs. The telescope uses strict thresholds for all real scores. -/
namespace Paper01.GapEndPhaseMany
noncomputable section
open GapEnd GapEndPhaseRun GapEndScore GapEndManyBound
variable {n : ℕ} [NeZero n]

theorem threshold_step (A : Board n) {t F : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (T m B : ℕ) (hm : 0 < m) (hF : 1 < F)
    (hlen : 4*F*m ≤ B) (u : ℝ) (h : Hist n) :
    kernel A t T m B (below (fun g => g.length < T) (score A t m F) (u+1)) h ≤ 
      below (fun g => g.length < T) (score A t m F) u h + Real.exp (-(m:ℝ)) := by
  classical
  by_cases hs : h.length < T
  · by_cases hlo : score A t m F h < u
    · have hb := (kernel_mono A ht ht' hA T m B
        (below (fun g => g.length < T) (score A t m F) (u+1)) (fun _ => 1)
        (fun g => by unfold below; split <;> norm_num) h).trans_eq
        (kernel_const A t T m B 1 h)
      rw [show below (fun g => g.length < T) (score A t m F) u h = 1 from
        if_pos ⟨hs,hlo⟩]
      linarith only [hb,Real.exp_pos (-(m:ℝ))]
    · have cmp : ∀ hp : Hist n,
          below (fun g => g.length < T) (score A t m F) (u+1) (hp++h) ≤ 
            bad A t h T m F hp := by
        intro hp
        by_cases he : (hp++h).length < T ∧ score A t m F (hp++h) < u+1
        · have gain := fail_gain A ht ht' hA hm hF h hp
              (by linarith only [he.2, le_of_not_gt hlo])
          have hdiv : 1/F < GapEndProposal.rate A t h hp := by
            apply (lt_div_iff₀ (ws_pos A t h)).2
            calc
              _ = ws A t h / F := by ring
              _ < _ := gain.2
          have hdiv' : F⁻¹ < GapEndProposal.rate A t h hp := by
            simpa only [one_div] using hdiv
          have hsh : ¬ T ≤ hp.length+h.length := by simpa using not_le.mpr he.1
          rw [show below (fun g => g.length < T) (score A t m F) (u+1) (hp++h) = 1 from
            if_pos he]
          simp [bad,blocked,hsh,not_le.mpr hdiv',not_le.mpr gain.1]
        · unfold below
          rw [if_neg he]
          unfold bad
          split <;> norm_num
      have bound := (phase_mono A t h T m ht ht' hA cmp B []).trans
        (pStall A t h T m B F ht ht' hA hF.le hlen)
      simpa [kernel,below,hlo] using bound
  · have cmp : ∀ hp : Hist n,
        below (fun g => g.length < T) (score A t m F) (u+1) (hp++h) ≤ 0 := by
      intro hp
      have sh : ¬(hp++h).length < T := by simp only [List.length_append]; omega
      exact le_of_eq (if_neg (fun hh => sh hh.1))
    have bound := (phase_mono A t h T m ht ht' hA cmp B []).trans_eq
      (phase_const A t h T m 0 B [])
    simp only [below,hs,false_and,if_false,zero_add]
    exact bound.trans (Real.exp_pos _).le

/-- Unfinished mass for the actual finite phase kernel, starting empty. -/
theorem unfinished (A : Board n) {t F D : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (T m B H : ℕ) (hm : 0 < m) (hF : 1 < F)
    (hlen : 4*F*m ≤ B)
    (drift : ∀ h : Hist n, h.length < T →
       Real.log (ws A t []) - Real.log (ws A t h) ≤ D)
    (cap : (T:ℝ)/m+D/Real.log F < H) :
    many A t T m B H (fun h => if h.length < T then 1 else 0) [] ≤ 
      H*Real.exp (-(m:ℝ)) := by
  classical
  let sc := score A t m F
  let rem := fun h : Hist n => h.length < T
  have term : (fun h : Hist n => if h.length < T then (1:ℝ) else 0) =
      below rem sc (sc []+H) := by
    funext h
    by_cases sh : h.length < T
    · have caph := below_cap A hm hF h sh (drift h sh) cap
      simp [below,rem,sc,sh,caph]
    · simp [below,rem,sh]
  rw [term]
  have endb := telescope _ (kernel_mono A ht ht' hA T m B) (kernel_shift A t T m B)
    rem sc (Real.exp (-(m:ℝ))) (threshold_step A ht ht' hA T m B hm hF hlen) H (sc []) []
  simpa [many,below] using endb

#print axioms unfinished
end
end Paper01.GapEndPhaseMany
