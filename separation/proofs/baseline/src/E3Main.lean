import Edge2Reward
import E3Numeric

namespace RangeProof
open Real Filter Finset Edge2 MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
universe u

/-- Output and distinct-address count eventually stabilize on every binary
input. The private tape, input and realized answers may determine the stop.
Only a measurable subevent of secure play is required. -/
def HaltingColumn (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (s Q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n))
    (Y : MatrixInput n → Ω → Mix (Fin n)) (C : MatrixInput n → Ω → ℝ)
    (win : MatrixInput n → Set Ω),
    ∀ A : MatrixInput n, NearModel.Binary A →
    (∀ w, ∃ t, ∀ k, t ≤ k → out w (observe ask k A w) = Y A w ∧
      ((addresses (observe ask k A w)).card:ℝ) = C A w) ∧
    MeasurableSet (win A) ∧ (2/3:ℝ) ≤ μ.real (win A) ∧
    (∀ w ∈ win A, Secure s A (Y A w)) ∧
    Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q

variable {n : ℕ} {s x Q : ℝ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Only the finitely many paired boards enter this reduction. -/
theorem actual [IsProbabilityMeasure μ] (hs : 0 < s) (hsx : s ≤ x) (hx : x ≤ 1/48)
    (num : Sufficient n x) (alg : HaltingColumn n μ s Q) :
    (1/230400)*F n x ≤ Q := by
  obtain ⟨m,d,k,l,p,u,ε,hm,hsz,hd,hk,hu,hp,he,small,hl,scale,numeric,loss⟩ := num
  obtain ⟨ask,out,Y,C,W,ok⟩ := alg
  have hx0 := hs.trans_le hsx
  have hb := le_min (hullBound hx0 (by linarith) hp hk m n)
    (smoothBound hx0 (by linarith) hp hk m (by omega : 0 < n))
  simp only [failureEq] at hb
  have static := ((add_le_add le_rfl ((staticBound hm hx0 hx hp he small hl scale n).trans
    (add_le_add hb le_rfl))).trans numeric)
  obtain ⟨r,surj⟩ := pairing hm hsz
  let win := fun B w => w ∈ W (paired r B)
  let cost := fun B => C (paired r B)
  have run (B : Board m n) := ok (paired r B) (pairBinary r B)
  apply loss.trans
  apply privateCoins (μ:=μ) hd hx0 (by linarith) hu hp (bad x d) win cost
    (fun B => (run B).2.1) (fun B => (run B).2.2.1) (fun B => (run B).2.2.2.2.1)
    (fun B => (run B).2.2.2.2.2) _ static
  intro w
  choose t stop using (fun B => (run B).1 w)
  let R := univ.sup t
  have reached (B : Board m n) := stop B R (le_sup (mem_univ B))
  obtain ⟨T,ht⟩ := transcriptTree (addr r) (orient r) (ask w) R (fun h => (out w h).val)
  refine ⟨T,?_,fun B => (Nat.cast_le.mpr (ht B).2).trans_eq (reached B).2⟩
  intro B hw good
  have g : Balanced x B ∧ Diffuse x d B := not_not.mp good
  have secure : Secure x (paired r B) (Y (paired r B) w) :=
    fun i => ((run B).2.2.2.1 w hw i).trans (add_le_add le_rfl hsx)
  have fit := decodeFit r surj g.1 secure
  have a : answer B T = (out w (observe ask R (paired r B) w)).val := (ht B).1
  rw [a,(reached B).1]
  exact ⟨g.2 _ fit,fit⟩

theorem column [IsProbabilityMeasure μ] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1/48 →
      ∀ {q : ℝ}, HaltingColumn k μ t q → c * F k t ≤ q := by
  obtain ⟨c,hc,H⟩ := through_zero
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with k hk
  intro t ht ht1 q alg
  obtain ⟨z,hle,hz,nums,b⟩ := hk t ht ht1
  exact b.trans (actual ht hle hz nums alg)

#print axioms actual
#print axioms column
end
end RangeProof

