import NearUnion
import NearSampling
import NearSimulation

/-! Adaptive collision bound for the actual capped entry rule on the
Section 10 nested-column oracle. The conditioning is on the simulated
prefix, before learning whether any previous query happened to collide. -/
namespace Paper01.NearRisk
open Finset Paper01.Adaptive Paper01.NearSimulation Paper01.NearBoards
open scoped Classical

noncomputable section
variable {n : ℕ}

def badWorlds (r : ℕ) (sizes : ℕ → ℕ) (rounds B : ℕ) (ask : Rule (Cell n) ℚ) :
    Finset (World n) :=
  univ.filter fun w => ∃ t : Fin rounds,
    ∃ q ∈ (capped ask B) t (run (capped ask B) (sim r sizes w) t),
      NearOracle.region r sizes w.1 w.2 t q

theorem risk_trace (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (p : ℝ) (hp : 0 ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (ask : Rule (Cell n) ℚ) :
    ((badWorlds r sizes rounds B ask).card : ℝ) ≤ ((B:ℝ)*p) * Fintype.card (World n) := by
  classical
  let doAsk := capped ask B
  let batch (t : Fin rounds) (w : World n) := doAsk t (run doAsk (sim r sizes w) t)
  let key (t : Fin rounds) (w : World n) := prefixKey sizes t.val w
  let region (t : Fin rounds) (w : World n) (q : Cell n) := NearOracle.region r sizes w.1 w.2 t q
  rw [show (B:ℝ)*p*Fintype.card (World n) = Fintype.card (World n)*(B:ℝ)*p by ring]
  have visible (t : Fin rounds) (u w : World n) (hw : key t u = key t w) :
      batch t u = batch t w := by
    exact visible_batches r sizes (fun _ _ ab br => h.mono ab br) doAsk u w t (by omega) hw
  have conditional (t : Fin rounds) (u : World n) (q : Cell n) (_hq : q ∈ batch t u) :
      ((univ.filter (fun w => key t w = key t u ∧ region t w q)).card:ℝ) ≤
      (univ.filter (fun w => key t w = key t u)).card * p := by
    have hrow : (t.val+1)/2 ≤ r := by omega
    have ha : t.val/2 < r := by omega
    have hpos : 0 < sizes (t.val/2) := by
      have hmono := h.mono ha.le le_rfl
      rw [h.last] at hmono
      omega
    have hcap : sizes (t.val/2) ≤ n := by
      rw [← h.start]
      exact h.mono (Nat.zero_le _) ha.le
    have card := NearSampling.cell_count r sizes t u q hrow hrn (h.drop _ ha).le hcap hpos
    exact card.trans (mul_le_mul_of_nonneg_left (ratio _ ha) (Nat.cast_nonneg _))
  have bound := NearUnion.adaptive_union key batch region p B hp visible (fun t u q hq => by
    convert! conditional t u q hq using 1 <;> congr!)
    (fun w => simulated_cost r sizes ask w B rounds)
  refine le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  simpa only [badWorlds,mem_filter,mem_univ,true_and,batch,doAsk,region] using hw

theorem agrees {r : ℕ} {sizes : ℕ → ℕ} (h : Thresholds n r sizes)
    (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (ask : Rule (Cell n) ℚ) (w : World n)
    (hb : w ∉ badWorlds r sizes rounds B ask) (bit : Bool) :
    run (capped ask B) (sim r sizes w) rounds =
      run (capped ask B) (fun _ => real r sizes bit w) rounds := by
  apply run_actual_eq_of_no_region r sizes (fun _ _ ab br => h.mono ab br)
    (capped ask B) w bit rounds hr
  intro t ht q hq hit
  apply hb
  exact mem_filter.mpr ⟨mem_univ _, ⟨t,ht⟩, q, hq, hit⟩

#print axioms risk_trace
end
end Paper01.NearRisk
