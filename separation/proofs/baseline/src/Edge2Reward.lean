import Edge2Uniform

/-! Only an input-dependent measurable subevent of successful outputs is
required. In particular no extra measurability is needed when weakening
the accuracy or projecting a joint success event to a column strategy. -/
namespace Edge2
open MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
open BinaryReduction.WholeWindow
noncomputable section
variable {m n d l k : ℕ} {s π ε u : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} {win : MatrixInput n → Set Ω}

def Rewards (μ : Measure Ω) (s : ℝ) (Q : ℝ) (R : ℕ) (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)) (win : MatrixInput n → Set Ω) :=
  ∀ A : MatrixInput n, NearModel.Binary A →
    let cost := fun w => ((addresses (observe ask R A w)).card : ℝ)
    MeasurableSet (win A) ∧ (2/3:ℝ) ≤ μ.real (win A) ∧
    (∀ w ∈ win A, Secure s A (out w (observe ask R A w))) ∧
    Integrable cost μ ∧ (∫ w, cost w ∂μ) ≤ Q

theorem Meets.rewards (ok : Meets μ s Q R ask out) :
    ∃ win, Rewards μ s Q R ask out win := by
  refine ⟨fun A => {w | Secure s A (out w (observe ask R A w))},?_⟩
  intro A hA
  have h := ok A hA
  exact ⟨h.1,h.2.1,fun _ a => a,h.2.2⟩

theorem Rewards.mono {s' : ℝ} (ok : Rewards μ s Q R ask out win) (hs : s ≤ s') :
    Rewards μ s' Q R ask out win := by
  intro A hA
  have h := ok A hA
  exact ⟨h.1,h.2.1,fun w hw i => (h.2.2.1 w hw i).trans
    (add_le_add le_rfl hs),h.2.2.2⟩

theorem gapSecure [NeZero n] (A : MatrixInput n) (x y : Mix (Fin n))
    (gap : fullGap (RealBoard A) x y ≤ s) : Secure s A y := by
  let H := Finset.univ.sup' Finset.univ_nonempty
    (fun i => Paper01.Upper.IntervalSolver.mean y (RealBoard A i))
  let L := Finset.univ.inf' Finset.univ_nonempty
    (fun j => Paper01.Upper.IntervalSolver.mean x (fun i => RealBoard A i j))
  have lo : lower (RealBoard A) x L := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  have hi : upper (RealBoard A) y H := fun i =>
    Finset.le_sup' (fun k => Paper01.Upper.IntervalSolver.mean y (RealBoard A k)) (Finset.mem_univ i)
  have h := (bounds_value lo hi).1
  change H-L ≤ s at gap
  intro i
  exact (hi i).trans (by linarith)

open Paper01.Upper.OutputMatch
theorem gapRewards [NeZero n] {D : InputClass}
    (alg : FirstReadAlgorithm (n:=n) μ D .gap s R Q) :
    ∃ ask out win, Rewards (n:=n) μ s Q R ask out win := by
  obtain ⟨ask,out,ok⟩ := alg
  refine ⟨ask,fun w tr => upperModelStrategy (out w tr).2,
    fun A => {w | BinaryReduction.WholeWindow.Good A s .gap (out w (observe ask R A w))},?_⟩
  intro A hA
  obtain ⟨_,hi,hc,hm,hp⟩ := ok A (binary_allowed D hA)
  refine ⟨hm,hp,?_,hi,hc⟩
  intro w hw
  exact gapSecure A (upperModelStrategy (out w (observe ask R A w)).1) _ hw

theorem jointRewards [NeZero n] {D : InputClass}
    (alg : FirstReadAlgorithm (n:=n) μ D .both s R Q) :
    ∃ ask out win, Rewards (n:=n) μ s Q R ask out win := by
  obtain ⟨ask,out,ok⟩ := alg
  refine ⟨ask,fun w tr => upperModelStrategy (out w tr).2.2,
    fun A => {w | BinaryReduction.WholeWindow.Good A s .both (out w (observe ask R A w))},?_⟩
  intro A hA
  obtain ⟨_,hi,hc,hm,hp⟩ := ok A (binary_allowed D hA)
  refine ⟨hm,hp,?_,hi,hc⟩
  intro w hw
  exact gapSecure A (upperModelStrategy (out w (observe ask R A w)).2.1) _ hw.2

variable [IsProbabilityMeasure μ]
private theorem rewardLower (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d)
    (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u) (hπ : Strict π)
    (static : allowance s π u m d +
      E (priorLaw m n s π) (fun B => flag (bad s d B)) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} {win : MatrixInput n → Set Ω} (ok : Rewards μ s Q R ask out win) :
    (m:ℝ)*d/8 ≤ Q := by
  obtain ⟨r,surj⟩ := pairing hm hsz
  let tr := fun B w => observe ask R (paired r B) w
  let event := fun B w => w ∈ win (paired r B)
  let cost := fun B w => ((addresses (tr B w)).card:ℝ)
  have run (B : Board m n) := ok (paired r B) (pairBinary r B)
  apply privateCoins (μ:=μ) hd hs hs' hu hπ (bad s d) event cost
    (fun B => (run B).1) (fun B => (run B).2.1) (fun B => (run B).2.2.2.1)
    (fun B => (run B).2.2.2.2) _ static
  intro w
  obtain ⟨t,ht⟩ := transcriptTree (addr r) (orient r) (ask w) R (fun h => (out w h).val)
  refine ⟨t,?_,fun B => Nat.cast_le.mpr (ht B).2⟩
  intro B hw good
  have g : Balanced s B ∧ Diffuse s d B := not_not.mp good
  have fit := decodeFit r surj g.1 ((run B).2.2.1 w hw)
  have a : answer B t = (out w (tr B w)).val := (ht B).1
  rw [a]
  exact ⟨g.2 _ fit,fit⟩

theorem uniformReward (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d) (hk : 0 < k)
    (hs : 0 < s) (hs' : s ≤ 1/48) (hu : 0 ≤ u) (hπ : Strict π)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε)
    (numeric : allowance s π u m d +
      (min (hullError m n k s π) (smoothError m n k s π) + spreadError n m l ε) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} {win : MatrixInput n → Set Ω} (ok : Rewards μ s Q R ask out win) :
    (m:ℝ)*d/8 ≤ Q := by
  have hb := le_min (hullBound hs (by linarith) hπ hk m n)
    (smoothBound hs (by linarith) hπ hk m (by omega : 0 < n))
  simp only [failureEq] at hb
  exact rewardLower hm hsz hd hs (by linarith) hu hπ
    ((add_le_add le_rfl ((staticBound hm hs hs' hπ he small hl hscale n).trans (add_le_add hb le_rfl))).trans numeric) ok


#print axioms gapRewards
#print axioms jointRewards
#print axioms uniformReward
end
end Edge2
