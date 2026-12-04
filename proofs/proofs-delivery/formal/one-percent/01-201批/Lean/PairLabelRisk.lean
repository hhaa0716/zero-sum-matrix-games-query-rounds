import PairRiskCount
import PairVisible
import GuardGeometry

/-! Apply the prefix counts to the actual hard-capped adaptive rule. The
geometric collision events do not inspect a query's noise bit. -/
namespace Paper01.PairAdaptive
open Finset Adaptive PairBase NearSimulation
open scoped Classical
noncomputable section

variable {n d r : ℕ} [NeZero n] [NeZero d] {t : ℕ → ℕ}

theorem label_risk (h : Geo.Shape n r (t 0) t) (m g : ℕ) (ask : Rule (Cell n) ℚ)
    (B : ℕ) (p : ℝ) (hp : 0≤p) (first : (r:ℝ)*(t 0)/(n*n)≤p)
    (ratio : ∀ a<r, (r:ℝ)/((n-r:ℕ):ℝ)*(t (a+1):ℝ)/(t a:ℝ)≤p) :
    ((labelBad r t m g ask B (d:=d)).card : ℝ) ≤
      Fintype.card (PairBase.World n d) * (B:ℝ) *
        (p + (m:ℝ)/n*(t r)/(t (r-1)) + (g:ℝ)/n/(t r)) := by
  let T := Fin (2*r+2)
  let key (j : T) (w : Labels n) := Geo.key (t 0) t j w
  let get (z : Noise n d) (j : T) (w : Labels n) := batch r t m ask B z j w
  let event (j : T) := rowcol (n:=n) r t m g j
  let a : ℝ := (m:ℝ)/n*(t r)/(t (r-1))
  let b : ℝ := (g:ℝ)/n/(t r)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have anti : ∀ i j, i ≤ j → j ≤ r → t j ≤ t i := by
    simpa only [PairShell.sizes_self] using h.mono
  have visible (z : Noise n d) (j : T) (u w : Labels n) (he : key j u = key j w) :
      get z j u = get z j w := batch_visible anti m ask B z u w (by have := j.isLt; omega) he
  have cell (j : T) (u : Labels n) (q : Cell n) :
      ((univ.filter (fun w => key j w = key j u ∧ event j w q)).card : ℝ) ≤
        (univ.filter (fun w => key j w = key j u)).card * (p+a+b) := by
    by_cases early : (j:ℕ) < 2*r+1
    · have h1 := Geo.shell_early h j (by omega) u q p hp first
          (by simpa only [PairShell.sizes_self] using ratio)
      have h2 := Geo.rect_early h j (by omega) u q m
      let P (L : Labels n) := GuardReplay.region r (t 0) t L.1 j q
      let Q (L : Labels n) := (L.2.symm q.1).val<m ∧ (L.1.2.symm q.2).val<t r
      have two := PairRiskCount.fiber_or (key j) u P Q p a
        (by unfold Geo.count Geo.fiber at h1; dsimp only [P,key]; convert! h1 using 1 <;> congr!)
        (by unfold Geo.count Geo.fiber at h2; dsimp only [Q,key,a]; simp only [PairShell.sizes_self] at h2; convert! h2 using 1 <;> congr!)
      have hle : p+a ≤ p+a+b := le_add_of_nonneg_right hb
      have total := two.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
      simp only [event,rowcol,if_pos early,P,Q] at *
      convert! total using 1; congr!
    · have last : (j:ℕ) = 2*r+1 := by have := j.isLt; omega
      have h1 := Geo.final_discrepancy h u q g
      have hle : b ≤ p+a+b := le_add_of_nonneg_left (add_nonneg hp ha)
      have total := h1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
      simp only [event,rowcol,key,last,lt_self_iff_false,if_false,Geo.count,Geo.fiber,b] at total ⊢
      convert! total using 1
  have budget (z : Noise n d) (w : Labels n) : ∑ j : T, (get z j w).length ≤ B := by
    change (∑ j : Fin (2*r+2), ((capped ask B) j
      (run (capped ask B) (sim r t m (w,z)) j)).length) ≤ B
    rw [sum_fin_batch_lengths]
    exact capped_budget .. 
  have bound := PairRiskCount.ordinary key get event (p+a+b) B (add_nonneg (add_nonneg hp ha) hb)
    visible (fun _ j u q _ => by convert! cell j u q using 1 <;> congr!) budget
  unfold labelBad
  unfold PairRiskCount.Hit at bound
  convert! bound using 1; congr!

#print axioms label_risk
end
end Paper01.PairAdaptive
