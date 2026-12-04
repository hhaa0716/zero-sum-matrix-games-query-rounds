import GapEndProposal

namespace Paper01.GapEndScore
noncomputable section
open Paper01.GapEnd
variable {n : ℕ} [NeZero n]

def score (A : Board n) (t : ℝ) (m : ℕ) (F : ℝ) (g : Hist n) : ℝ :=
  g.length/(m:ℝ) - Real.log (ws A t g)/Real.log F

theorem fail_gain (A : Board n) {t F : ℝ} {m : ℕ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (hm : 0 < m) (hF : 1 < F) (g hp : Hist n)
    (small : score A t m F (hp++g) < score A t m F g+1) :
    hp.length < m ∧ ws A t g/F < ws A t (hp++g) := by
  have lp : 0 < Real.log F := Real.log_pos hF
  have fp : 0 < F := by linarith
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have dec := GapEndProposal.rate_le_one A t ht ht' hA g hp
  change ws A t (hp++g)/ws A t g ≤ 1 at dec
  have down := (div_le_one (ws_pos A t g)).1 dec
  have ld := Real.log_le_log (ws_pos A t (hp++g)) down
  have non := div_nonneg (sub_nonneg.mpr ld) lp.le
  have pos := div_nonneg (Nat.cast_nonneg (α:=ℝ) hp.length) mp.le
  have dlt : (hp.length:ℝ)/m +
      (Real.log (ws A t g)-Real.log (ws A t (hp++g)))/Real.log F < 1 := by
    simp only [score,List.length_append,Nat.cast_add,add_div] at small
    rw [sub_div]
    linarith only [small]
  constructor
  · by_contra! h
    have h' : (m:ℝ) ≤ hp.length := by exact_mod_cast h
    linarith only [dlt,non,(one_le_div mp).2 h']
  · by_contra! h
    have l := Real.log_le_log (ws_pos A t (hp++g)) h
    rw [Real.log_div (ws_pos A t g).ne' fp.ne'] at l
    have big := (one_le_div lp).2 (show Real.log F ≤ 
      Real.log (ws A t g)-Real.log (ws A t (hp++g)) by linarith)
    linarith only [dlt,pos,big]

omit [NeZero n] in
/-- Every incomplete terminal state satisfies the threshold used to
remove the score from the final bad event. -/
theorem below_cap (A : Board n) {t F D : ℝ} {m T H : ℕ}
    (hm : 0 < m) (hF : 1 < F) (g : Hist n) (short : g.length < T)
    (drift : Real.log (ws A t []) - Real.log (ws A t g) ≤ D)
    (cap : (T:ℝ)/m+D/Real.log F < H) :
    score A t m F g < score A t m F [] + H := by
  have l : (g.length:ℝ) ≤ T := by exact_mod_cast short.le
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have a := div_le_div_of_nonneg_right l hm'.le
  have b := div_le_div_of_nonneg_right drift (Real.log_pos hF).le
  rw [sub_div] at b
  simp only [score,List.length_nil,Nat.cast_zero,zero_div,zero_sub]
  linarith only [a,b,cap]

end
end Paper01.GapEndScore
