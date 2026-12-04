import DiagTwoRate
import FrontHistory
import FrontSurvivor
import FrontCenterSampling

/-! The trace-dependent threshold test. Every good observed round excludes
simultaneously affordable future cuts. Actual minimizing centers of the
public trace would have such a round if both polytopes survived the horizon. -/
namespace Paper01.DiagTrialEnd
open Finset Paper01.Upper Paper01.Upper.DenseTransfer Paper01.Upper.IntervalSolver
open FrontTwoRate FrontCenterSampling FrontHistory FrontSurvivor FrontBlind FrontCover
noncomputable section
variable {n : ℕ} [NeZero n]

def Excludes (A : Fin n → Fin n → ℝ) (a e v : ℝ) (h : Hist n)
    (i : ℕ) (ex ey : Mix (Fin n)) : Prop :=
  ∀ nx ny : Mix (Fin n), v+e ≤ pay A nx.val ey.val → pay A ex.val ny.val ≤ v-e →
    tailMass nx.val (cap a (Xcenter h i (v+e))) ≤ small a e →
    tailMass nx.val (cap (1/4) (Xcenter h i (v+e))) ≤ large a e →
    tailMass ny.val (cap a (Ycenter h i (v-e))) ≤ small a e →
    tailMass ny.val (cap (1/4) (Ycenter h i (v-e))) ≤ large a e → False

theorem excludes_prefix {A : Fin n → Fin n → ℝ} {a e v : ℝ} {h h' : Hist n}
    {i : ℕ} (p : Prefix i h h') {ex ey : Mix (Fin n)} :
    Excludes A a e v h i ex ey ↔ Excludes A a e v h' i ex ey := by
  obtain ⟨hx,hy⟩ := prefix_centers p (v+e) (v-e)
  unfold Excludes
  rw [hx,hy]

theorem excludes_of_round (A M : Fin n → Fin n → ℝ) (a e v : ℝ) (h : Hist n) (i : ℕ)
    (ha : 0<a) (ha1 : a≤1/4) (he : 0<e) (Sr Lr Sc Lc : Set (Fin n))
    (x y : Fin n → ℝ) (w : ℝ) (ex ey : Mix (Fin n))
    (hA : ∀ r c, A r c ∈ Set.Icc (0:ℝ) 1) (hM : ∀ r c, M r c ∈ Set.Icc (0:ℝ) 1)
    (agree : ∀ r c, visible Sr Sc Lr Lc r c → A r c = M r c)
    (hx : Local Sr Lr (small a e) (large a e) x)
    (hy : Local Sc Lc (small a e) (large a e) y)
    (rowUpper : ∀ z, Local Sr Lr (small a e) (large a e) z → pay M z y ≤ w)
    (colLower : ∀ z, Local Sc Lc (small a e) (large a e) z → w ≤ pay M x z)
    (rowApprox : ∀ j, |dot ex.val (fun r => A r j)-dot x (fun r => A r j)| ≤ e/16)
    (colApprox : ∀ r, |dot ey.val (A r)-dot y (A r)| ≤ e/16)
    (rs : ColumnCover (fun j r => A r j) Sr (cap a (Xcenter h i (v+e))) (e/16))
    (rl : ColumnCover (fun j r => A r j) Lr (cap (1/4) (Xcenter h i (v+e))) (e/16))
    (cs : ColumnCover A Sc (cap a (Ycenter h i (v-e))) (e/16))
    (cl : ColumnCover A Lc (cap (1/4) (Ycenter h i (v-e))) (e/16)) :
    Excludes A a e v h i ex ey := by
  intro u z ur zc h1 h2 h3 h4
  apply incompatible hA hM agree hx hy rowUpper colLower rowApprox colApprox
    u.property z.property ur zc (cap_order ha1 _) (cap_order ha1 _) rs rl cs cl h1 h2 h3 h4
  have hp := (thresholds ha he).2.2
  nlinarith only [he,hp]

private theorem trace_centers (scores : ℕ → Fin n → ℝ) (w : ℝ) (T : ℕ)
    (survive : (DensePotential.feasible scores (range T) w).Nonempty) :
    Centers scores w T range (fun i => (center scores i w).val) := by
  constructor
  · intro i _
    exact range_mono (Nat.le_succ i)
  · intro i hi
    apply center_spec
    obtain ⟨z,sz⟩ := survive
    exact ⟨z,sz.1,fun j hj => sz.2 j (range_mono hi hj)⟩

theorem finish_trial (A : Fin n → Fin n → ℝ) (a e v : ℝ) (ha : 0<a) (he : 0<e)
    (h : Hist n) (obs : Observed A h (DiagTwoRate.inner a e))
    (steps : ∀ i < DiagTwoRate.inner a e, Excludes A a e v h i (h.xs i) (h.ys i)) :
    FrontGrid.Good A v e (output h (DiagTwoRate.inner a e) v e) := by
  apply output_good obs
  intro no
  obtain ⟨hx,hy⟩ := nonempty_of_none no
  let px (i : ℕ) := Xcenter h i (v+e)
  let py (i : ℕ) := Ycenter h i (v-e)
  have cx := trace_centers _ _ _ hx
  have cy := trace_centers _ _ _ hy
  obtain ⟨i,hi,h1,h2,h3,h4⟩ := DiagTwoRate.centers_step ha he (NeZero.pos n) _ _ _ _ range range
    (fun i => (px i).val) (fun i => (py i).val) cx cy
  have sx := (cx.2 (i+1) (by omega)).1.2 i (mem_range.mpr (Nat.lt_succ_self i))
  have sy := (cy.2 (i+1) (by omega)).1.2 i (mem_range.mpr (Nat.lt_succ_self i))
  have rows := (obs i hi).1
  have cols := (obs i hi).2
  have rx : v+e ≤ pay A (px (i+1)).val (h.ys i).val := by
    have hneg := neg_le_neg sx
    simpa only [px,Xcenter,Xscores,neg_mul,mul_neg,sum_neg_distrib,neg_neg,rows,mean,pay,dot,
      mul_comm] using hneg
  have yc : pay A (h.xs i).val (py (i+1)).val ≤ v-e := by
    rw [pay,←dot_swap]
    simpa only [py,Ycenter,cols,mean,dot,mul_comm] using sy
  exact steps i hi (px (i+1)) (py (i+1)) rx yc h1 h3 h2 h4

end
end Paper01.DiagTrialEnd
