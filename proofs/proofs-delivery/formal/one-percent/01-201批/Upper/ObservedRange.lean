import CrossMain
import CrossNearLinear

/-! A mixed pair and a computable interval, using all of the completed
phases. Its width depends on the spread of the observed restricted values. -/
namespace BinaryReduction.ObservedRange

open Finset Paper01.Upper.IntervalSolver Paper01.Upper.ZeroError
open CrossRun CrossHistory CrossAverage CrossParameters CrossMain Paper01.Adaptive
noncomputable section

abbrev Phases (n N : ℕ) := Fin (N+1) → Phase (Fin n) (Fin n)

def minVal {n N : ℕ} (p : Phases n N) : ℝ := univ.inf' univ_nonempty (fun t => (p t).w)
def maxVal {n N : ℕ} (p : Phases n N) : ℝ := univ.sup' univ_nonempty (fun t => (p t).w)
def spread {n N : ℕ} (p : Phases n N) : ℝ := maxVal p - minVal p
def width {n N : ℕ} (δ : ℝ) (p : Phases n N) : ℝ := (1+spread p)/(N+1) + 2*δ

structure Certificate (n : ℕ) where
  answer : CrossTrimmedRun.Report n
  phaseSpread : ℝ

def report {n N : ℕ} (δ : ℝ) (p : Phases n N) : Certificate n :=
  let W := phaseMean (fun t => (p t).w)
  let L := W - δ - maxVal p/(N+1)
  let U := W + δ + (1-minVal p)/(N+1)
  ⟨⟨phaseMix (fun t => (p t).x), phaseMix (fun t => (p t).y), (L+U)/2⟩, spread p⟩

private theorem mean_except {T : ℕ} [NeZero T] (p w : Fin T → ℝ) (c δ : ℝ)
    (all : ∀ t, p t - w t ≤ c) (hd : 0 ≤ δ)
    (uniq : ∀ t u, w t + δ < p t → w u + δ < p u → t=u) :
    phaseMean p ≤ phaseMean w + δ + c/T := by
  classical
  have one : ∃ e : Fin T, ∀ t, t ≠ e → p t ≤ w t + δ := by
    by_cases h : ∃ e, w e + δ < p e
    · obtain ⟨e, he⟩ := h
      exact ⟨e,fun t ht => le_of_not_gt (fun h' => ht (uniq t e h' he))⟩
    · exact ⟨0,fun t _ => le_of_not_gt (fun ht => h ⟨t,ht⟩)⟩
  obtain ⟨e,he⟩ := one
  have h := sum_le_sum (s:=univ) (g:=fun t => w t + δ + (if t=e then c else 0))
    (fun t _ => show p t ≤ _ by
      by_cases hte : t=e
      · simp only [if_pos hte]; linarith [all t]
      · simpa [hte] using he t hte)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, if_true] at h
  have hp : (0:ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  unfold phaseMean
  field_simp [hp.ne']
  nlinarith

theorem sound {n N m : ℕ} [NeZero n] [NeZero m]
    (A : CrossPlan.Oracle n) {δ : ℝ} (hδ : 0<δ) (r c : Fin m → Fin n) :
    let p := CrossPlan.stream hδ r c A N
    let o := (report δ p).answer
    fullGap (CrossPlan.pay A) o.row o.col ≤ width δ p ∧
      |o.value-gameValue (CrossPlan.pay A)| ≤ width δ p/2 := by
  classical
  let B := CrossPlan.pay A
  let hB := CrossPlan.pay_range A
  let S := seed r c
  let F := select B hB hδ
  let R := ideal B δ S F
  let p := CrossPlan.stream hδ r c A N
  have hv (t : ℕ) : valid B (R t) (pick B hB hδ (R t)) := by
    have hr : r 0 ∈ (R t).rows :=
      rows_mono B δ S F (Nat.zero_le t) (mem_image_of_mem r (mem_univ 0))
    have hc : c 0 ∈ (R t).cols :=
      cols_mono B δ S F (Nat.zero_le t) (mem_image_of_mem c (mem_univ 0))
    rw [pick, dif_pos (show (R t).rows.Nonempty ∧ (R t).cols.Nonempty from
      ⟨⟨_,hr⟩,⟨_,hc⟩⟩)]
    exact Subtype.property _
  have safe (t : ℕ) : locallySafe B δ (R t) (phaseAt B δ S F t) := by
    simpa [locallySafe,R,F,phaseAt,select,empirical_mean] using (hv t).2
  obtain ⟨ru, cu⟩ := no_second_violation (T:=N+1) B δ S F (fun t _ => safe t)
  let w := fun t : Fin (N+1) => (p t).w
  have low (t : Fin (N+1)) : minVal p ≤ w t := inf'_le _ (mem_univ t)
  have high (t : Fin (N+1)) : w t ≤ maxVal p := le_sup' _ (mem_univ t)
  have hrng (t : Fin (N+1)) : w t ∈ Set.Icc 0 1 := (hv t).1
  let d : ℝ := N+1
  let L := phaseMean w - δ - maxVal p/d
  let U := phaseMean w + δ + (1-minVal p)/d
  let b : State (Fin n) (Fin n) :=
    ⟨L,U,phaseMix (fun t => (p t).x),phaseMix (fun t => (p t).y)⟩
  have hneg : phaseMean (fun t => -w t) = -phaseMean w := by
    simp [phaseMean, neg_div]
  apply output_guarantee (b:=b)
  · constructor
    · intro j
      let g := fun t : Fin (N+1) => mean (p t).x (fun i => B i j)
      have hg (t) : 0 ≤ g t := by simpa [g] using mean_mono (p t).x (fun i => (hB i j).1)
      have h := mean_except (fun t => -g t) (fun t => -w t) (maxVal p) δ
        (fun t => by linarith [hg t, high t]) hδ.le
        (fun t u ht hu => cu j t u (by change g t < w t-δ; linarith)
          (by change g u < w u-δ; linarith))
      have hh : phaseMean (fun t => -g t) = -phaseMean g := by simp [phaseMean, neg_div]
      rw [hh, hneg] at h
      change L ≤ mean (phaseMix _) _
      rw [mean_phaseMix]
      change phaseMean w - δ - maxVal p/(N+1) ≤ phaseMean g
      push_cast at h
      linarith
    · intro i
      let g := fun t : Fin (N+1) => mean (p t).y (B i)
      have hg (t) : g t ≤ 1 := by simpa [g] using mean_mono (p t).y (fun j => (hB i j).2)
      have h := mean_except g w (1-minVal p) δ
        (fun t => by linarith [hg t, low t]) hδ.le
        (fun t u ht hu => ru i t u ht hu)
      change mean (phaseMix _) _ ≤ U
      rw [mean_phaseMix]
      simpa [g,U,d] using h
  · change (phaseMean w + δ + (1-minVal p)/(N+1)) -
      (phaseMean w - δ - maxVal p/(N+1)) ≤ (1+(maxVal p-minVal p))/(N+1)+2*δ
    apply le_of_eq
    ring

#print axioms sound
end
end BinaryReduction.ObservedRange
