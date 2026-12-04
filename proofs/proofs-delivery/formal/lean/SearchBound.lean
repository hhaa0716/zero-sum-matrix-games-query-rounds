import SearchAggregation
import SearchOracle

/-! Search success for the actual matrices, averaged over all hidden
labelings and with a fixed private random tape. -/

namespace Paper01.PathCollision

open Finset Paper01.Adaptive Paper01.Path HiddenPath.Search
open scoped Classical

/-- Minimum probability an ordinary s-equilibrium must assign to the terminal
row of the enabled path with k=m+1 positive pulses. -/
noncomputable def terminalThreshold (m : ℕ) (s : ℝ) : ℝ :=
  2*((m:ℝ)+1) * (1/(2*((m:ℝ)+1)*((m:ℝ)+2))-2*s)

/-- The algorithm returns an ordinary two-sided approximate Nash equilibrium
on the actual matrix reached by this hidden placement. -/
def searchOK (m n : ℕ) (hn : 2*(m+1)+1 < n) (ask : Rule (Cell n) ℚ)
    (outX outY : RowOutput n) (rounds : ℕ) (s : ℝ) (w : World n) : Prop :=
  let h : (m+1)+1 ≤ n := by omega
  let L := labels (k := m+1) h w
  OrdinaryNash (fun i j => (oracle L true (i,j) : ℝ))
    (actualRow h ask outX rounds w) (actualRow h ask outY rounds w) s

/-- Fixed-tape success bound on uniformly labeled instances, for k=m+1.
The first term charges reading a hidden edge. The second term charges the
chance of putting enough mass on the still uniform final row. -/
theorem search_fraction_le (m n : ℕ) (hn : 2*(m+1)+1 < n) (ask : Rule (Cell n) ℚ)
    (outX outY : RowOutput n) (rounds B : ℕ) (hr : rounds ≤ 2*(m+1)) (s : ℝ)
    (ha : 0 < terminalThreshold m s) :
    ((univ.filter (searchOK m n hn (capped ask B) outX outY rounds s)).card : ℝ) ≤
      (2*((m:ℝ)+1)*B / ((n:ℝ)-2*((m:ℝ)+1)-1)^2 +
       1/(terminalThreshold m s * ((n:ℝ)-((m:ℝ)+1)))) * Fintype.card (World n) := by
  classical
  let k := m+1
  let h : k+1 ≤ n := by dsimp [k]; omega
  let rule := capped ask B
  let a := terminalThreshold m s
  let d := n-2*k-1
  let N := Fintype.card (World n)
  let hit := univ.biUnion (fun t : Fin rounds => badAt h rule t.val)
  let heavy := heavyRows h (simRow h rule outX rounds) a
  let ok := univ.filter (searchOK m n hn rule outX outY rounds s)
  have sub : ok ⊆ heavyRows h (actualRow h rule outX rounds) a := by
    intro w hw
    have hN := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, search_terminal_mass m n (by omega) w _ _ s hN⟩
  have htotal : ok.card ≤ hit.card + heavy.card :=
    (card_le_card sub).trans (real_heavy_count_le h rule outX hr a)
  have hhit : hit.card * d^2 ≤ N * ((2*k)*B) := by
    apply unseen_count h rule rounds B hr
    intro w
    change (∑ t : Fin rounds, (rule t.val (run rule (simulator (labels h w)) t.val)).length) ≤ B
    rw [sum_fin_batch_lengths]
    exact capped_budget ask B _ rounds
  have hh : (heavy.card:ℝ) * (a * ((n-k:ℕ):ℝ)) ≤ N :=
    simulated_heavy_count h rule outX hr ha
  have hdpos : 0 < (d:ℝ) := by
    exact_mod_cast (show 0 < d by dsimp [d,k]; omega)
  have hnpos : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  have HC : (hit.card:ℝ) * (d:ℝ)^2 ≤ (N:ℝ) * (2*(k:ℝ)*B) := by exact_mod_cast hhit
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hdpos)).mpr HC
  have h₂ := (le_div_iff₀ (mul_pos ha hnpos)).mpr hh
  have H : (ok.card:ℝ) ≤
      (2*(k:ℝ)*B/(d:ℝ)^2 + 1/(a*((n-k:ℕ):ℝ))) * (N:ℝ) := by
    calc
      _ ≤ (hit.card:ℝ) + heavy.card := by exact_mod_cast htotal
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)
  have hd : (d:ℝ) = (n:ℝ)-2*((m:ℝ)+1)-1 := by
    dsimp [d,k]
    rw [Nat.cast_sub (show 1 ≤ n-2*(m+1) by omega),Nat.cast_sub (show 2*(m+1) ≤ n by omega)]
    push_cast; ring
  have hrn : ((n-k:ℕ):ℝ) = (n:ℝ)-((m:ℝ)+1) := by
    rw [Nat.cast_sub (show k ≤ n by omega)]
    simp [k]
  rw [hd,hrn] at H
  simpa [ok,rule,k,a,N] using H

#print axioms search_fraction_le
end Paper01.PathCollision
