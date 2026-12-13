import PaperHit
import PaperPairs

/-! On each pre-batch key fibre, count disagreements with either board.
Apply the bound to the addresses selected by the simulated past. The one
exceptional set controls equality of both full histories, including outputs
read from the history at an earlier stopping time. -/
namespace Paper01.PaperSix
open Finset Lean01.UniformCompletion Adaptive NearSimulation NearBoards
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem key_fiber (sizes : ℕ → ℕ) (m : ℕ) (u : World n) :
    univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u) =
      wholeFiber (NearSamplingRows.prefix n ((m+1)/2))
        (NearSamplingColumns.upper (n := n) (sizes (m/2))) u.1 u.2 := by
  ext w
  simp [prefixKey_eq, wholeFiber, NearSamplingRows.prefix, NearSamplingColumns.upper]

theorem sharp_cell_count (r : ℕ) (sizes : ℕ → ℕ) (m : ℕ) (u : World n) (q : Cell n)
    (h : Thresholds n r sizes) (hm : m < 2*r-1)
    (hrows : (m+1)/2 ≤ r) (hr : r<n) (hnext : sizes (m/2+1) ≤ sizes (m/2))
    (hcap : sizes (m/2) ≤ n) (hpos : 0 < sizes (m/2)) :
    ((univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
        miss r sizes m w q)).card : ℝ) ≤
      (univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u)).card *
        ((2:ℝ)/(n-r:ℕ) * (sizes (m/2+1):ℝ) / (sizes (m/2):ℝ)) := by
  let S := NearSamplingRows.prefix n ((m+1)/2)
  let R (j : Fin n) := ranks n r sizes m j.val
  let F := wholeFiber S (NearSamplingColumns.upper (n:=n) (sizes (m/2))) u.1 u.2
  let E := F.filter (fun w => w.1.symm q.1 ∈ R (w.2.symm q.2) ∧ (w.2.symm q.2).val < sizes (m/2+1))
  have key : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u) = F :=
    key_fiber sizes m u
  have hit : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
        miss r sizes m w q) ⊆ E := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨by rw [← key]; exact mem_filter.mpr ⟨mem_univ _, hw₁⟩,
      miss_mem w q h hm hw₂⟩
  have disjoint (j i : Fin n) (hi : i ∈ R j) : i ∉ S := by
    exact fun h' => (not_lt_of_ge (ranks_free hi)) ((NearSamplingRows.mem_prefix i).mp h')
  have hc := joint_count_two S R (sizes (m/2)) (sizes (m/2+1))
    hcap hnext disjoint (fun j => ranks_card n r sizes m j.val h) u.1 u.2 q
  change E.card * ((n-S.card) * sizes (m/2)) ≤ 2 * sizes (m/2+1) * F.card at hc
  rw [←Nat.mul_assoc] at hc
  have sr : S.card ≤ r := (NearSamplingRows.prefix_card_le n _).trans hrows
  have hn : E.card * (n-r) * sizes (m/2) ≤ 2 * sizes (m/2+1) * F.card := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left sr n))).trans
      hc
  have hreal : (E.card:ℝ) * (n-r:ℕ) * sizes (m/2) ≤ (2:ℝ)*sizes (m/2+1)*F.card := by
    exact_mod_cast hn
  refine le_trans (Nat.cast_le.mpr (card_le_card hit)) ?_
  rw [key]
  have hd : 0 < ((n-r:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have ht : 0 < (sizes (m/2):ℝ) := by exact_mod_cast hpos
  calc
    _ ≤ ((2:ℝ)*sizes (m/2+1)*F.card) / (((n-r:ℕ):ℝ)*sizes (m/2)) := by
      apply (le_div_iff₀ (mul_pos hd ht)).mpr
      simpa [mul_assoc] using hreal
    _ = _ := by ring

def badWorlds (r : ℕ) (sizes : ℕ → ℕ) (rounds B : ℕ) (ask : Rule (Cell n) ℚ) :
    Finset (World n) :=
  univ.filter fun w => ∃ t : Fin rounds,
    ∃ q ∈ (capped ask B) t (run (capped ask B) (sim r sizes w) t),
      miss r sizes t w q

theorem risk_trace (r : ℕ) (sizes : ℕ → ℕ) (h : Thresholds n r sizes)
    (hrn : r<n) (rounds B : ℕ) (hr : rounds ≤ 2*r-1) (p : ℝ) (hp : 0 ≤ p)
    (ratio : ∀ a < r, (2:ℝ)/((n-r:ℕ):ℝ)*(sizes (a+1):ℝ)/(sizes a:ℝ) ≤ p)
    (ask : Rule (Cell n) ℚ) :
    ((badWorlds r sizes rounds B ask).card : ℝ) ≤ ((B:ℝ)*p) * Fintype.card (World n) := by
  classical
  let doAsk := capped ask B
  let batch (t : Fin rounds) (w : World n) := doAsk t (run doAsk (sim r sizes w) t)
  let key (t : Fin rounds) (w : World n) := prefixKey sizes t.val w
  let region (t : Fin rounds) (w : World n) (q : Cell n) := miss r sizes t w q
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
    have card := sharp_cell_count r sizes t u q h (by omega) hrow hrn (h.drop _ ha).le hcap hpos
    exact card.trans (mul_le_mul_of_nonneg_left (ratio _ ha) (Nat.cast_nonneg _))
  have bound := NearUnion.adaptive_union key batch region p B hp visible (fun t u q hq => by
    convert! conditional t u q hq using 1 <;> congr!)
    (fun w => simulated_cost r sizes ask w B rounds)
  refine le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  simpa only [badWorlds,mem_filter,mem_univ,true_and,batch,doAsk,region] using hw

theorem agrees {r : ℕ} {sizes : ℕ → ℕ} (_h : Thresholds n r sizes)
    (rounds B : ℕ) (_hr : rounds ≤ 2*r-1) (ask : Rule (Cell n) ℚ) (w : World n)
    (hb : w ∉ badWorlds r sizes rounds B ask) (bit : Bool) :
    run (capped ask B) (sim r sizes w) rounds =
      run (capped ask B) (fun _ => real r sizes bit w) rounds := by
  apply run_eq_on_simulated_queries
  intro t ht q hq
  by_contra hit
  apply hb
  exact mem_filter.mpr ⟨mem_univ _, ⟨t,ht⟩, q, hq, bit, hit⟩

#print axioms sharp_cell_count
#print axioms risk_trace
#print axioms agrees
end
end Paper01.PaperSix
