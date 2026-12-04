import PathCollision

/-!
# Testing the two hidden path values with a fixed private tape

The path-dependent simulator is not an oracle given to the real algorithm.
It appears only in the event used to bound the two-input success count.
-/

namespace Paper01.Estimation

open Paper01.Adaptive Paper01.Path Finset
open scoped Classical

variable {R C W : Type*} [DecidableEq R] [DecidableEq C] [Fintype W] {k : ℕ}

def estimate (ask : Rule (R × C) ℚ) (output : Transcript (R × C) ℚ → ℝ)
    (L : Labels k R C) (bit : Bool) (rounds : ℕ) : ℝ :=
  output (run ask (fun _ => oracle L bit) rounds)

noncomputable def countCorrect (lab : W → Labels k R C) (ask : Rule (R × C) ℚ)
    (output : Transcript (R × C) ℚ → ℝ) (bit : Bool) (rounds : ℕ) (v s : ℝ) : ℕ :=
  ∑ w, if |estimate ask output (lab w) bit rounds - v| ≤ s then 1 else 0

def UnseenDuring (L : Labels k R C) (ask : Rule (R × C) ℚ) (rounds : ℕ) : Prop :=
  ∃ t < rounds, ∃ cell ∈ ask t (run ask (simulator L) t), UnseenEdge L t cell

noncomputable def unseenWorlds (lab : W → Labels k R C)
    (ask : Rule (R × C) ℚ) (rounds : ℕ) : Finset W := by
  classical
  exact univ.filter (fun w => UnseenDuring (lab w) ask rounds)

/-- Exact integer counting inequality before normalizing by two bits and
the number of uniform path placements. The algorithm and its final output rule
are the same for each hidden bit and every unknown labeling. -/
theorem countCorrect_add_le (lab : W → Labels k R C) (ask : Rule (R × C) ℚ)
    (output : Transcript (R × C) ℚ → ℝ) (rounds : ℕ)
    (hr : rounds ≤ 2*k) (v₀ v₁ s : ℝ) (hgap : 2*s < v₁ - v₀) :
    countCorrect lab ask output false rounds v₀ s +
      countCorrect lab ask output true rounds v₁ s ≤
        Fintype.card W + (unseenWorlds lab ask rounds).card := by
  classical
  let ex : Experiment (R × C) ℚ W :=
    { ask := fun _ => ask, output := fun _ => output,
      sim := fun w => simulator (lab w),
      oracle := fun b w => oracle (lab w) b, rounds := rounds }
  have h := ex.success_count_le univ v₀ v₁ s hgap
  have hbad (w : W) : ex.bad w → UnseenDuring (lab w) ask rounds := by
    rintro ⟨t, ht, q, hq, hdiff⟩
    refine ⟨t, ht, q, hq, ?_⟩
    by_contra hsafe
    have ht' : t < 2*k := by simp [ex] at ht; omega
    have eqv (b : Bool) := answer_eq_of_no_unseen (lab w) b t ht' q hsafe
    exact hdiff.elim (fun hne => hne (eqv false)) (fun hne => hne (eqv true))
  have hn : (∑ w, if ex.bad w then 1 else 0 : ℕ) ≤
      (∑ w, if UnseenDuring (lab w) ask rounds then 1 else 0 : ℕ) := by
    apply sum_le_sum
    intro w _
    by_cases hh : ex.bad w
    · simp [hh, hbad w hh]
    · simp [hh]
  have hc : (∑ w, if UnseenDuring (lab w) ask rounds then 1 else 0 : ℕ) =
      (unseenWorlds lab ask rounds).card := by
    simp [unseenWorlds]
  have result := h.trans (Nat.add_le_add_left (hn.trans_eq hc) univ.card)
  convert! result using 1

/-- The two target values are 1/2 and 1/2 + 1/[2k(k+1)]. This implication
turns a collision count for the simulator into the fair-bit success bound
for an estimator with arbitrary transcript-dependent output. -/
theorem success_fraction (lab : W → Labels k R C) [Nonempty W] (ask : Rule (R × C) ℚ)
    (output : Transcript (R × C) ℚ → ℝ) (rounds : ℕ) (hr : rounds ≤ 2*k)
    (s : ℝ) (hgap : s < 1 / (4 * (k:ℝ) * (k+1)))
    (m B : ℕ) (hm : 0 < m)
    (collide : (unseenWorlds lab ask rounds).card * (m*m) ≤
      Fintype.card W * (2*k*B)) :
    ((countCorrect lab ask output false rounds (1/2) s +
      countCorrect lab ask output true rounds (1/2 + 1/(2*(k:ℝ)*(k+1))) s : ℕ) : ℝ) /
        (2 * Fintype.card W) ≤ 1/2 + ((2*k*B:ℕ):ℝ)/(2*(m:ℝ)^2) := by
  have hgap' : 2*s < (1/2 + 1/(2*(k:ℝ)*(k+1))) - 1/2 := by
    have hd : 2 * (1/(4*(k:ℝ)*(k+1))) = 1/(2*(k:ℝ)*(k+1)) := by
      by_cases hk : (k:ℝ) = 0
      · simp [hk]
      · have hk' : (k:ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
    linarith only [hgap, hd]
  have total := countCorrect_add_le lab ask output rounds hr _ _ s hgap'
  have hc : ((unseenWorlds lab ask rounds).card : ℝ) * (m:ℝ)^2 ≤
      (Fintype.card W:ℝ) * ((2*k*B:ℕ):ℝ) := by
    rw [pow_two]
    exact_mod_cast collide
  have ht : ((countCorrect lab ask output false rounds (1/2) s +
      countCorrect lab ask output true rounds (1/2 + 1/(2*(k:ℝ)*(k+1))) s : ℕ):ℝ) ≤
      (Fintype.card W:ℝ) + (unseenWorlds lab ask rounds).card := by exact_mod_cast total
  have hs : 0 < (Fintype.card W:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
  apply (div_le_iff₀ (by positivity)).2
  apply ht.trans
  have hp : 0 < (2:ℝ)*m^2 := by positivity
  field_simp [ne_of_gt (show (0:ℝ) < m by exact_mod_cast hm)]
  nlinarith

open Paper01.PathCollision

/-- The fair-bit value-estimation success probability for the actual two paths,
under two independently uniform full label permutations, with the algorithm's
private tape fixed and at most `B` total queries. The oracle always returns the
entries of the full real matrix, not the simulator's truncated matrix. -/
theorem capped_estimator_bound {n k : ℕ} (hn : 2*k+1 < n)
    (ask : Rule (Cell n) ℚ) (output : Transcript (Cell n) ℚ → ℝ)
    (rounds B : ℕ) (hr : rounds ≤ 2*k) (s : ℝ)
    (hs : s < 1 / (4*(k:ℝ)*(k+1))) :
    let lab := labels (by omega : k+1 ≤ n)
    let rule := capped ask B
    ((countCorrect lab rule output false rounds (1/2) s +
      countCorrect lab rule output true rounds (1/2 + 1/(2*(k:ℝ)*(k+1))) s : ℕ):ℝ) /
      (2 * Fintype.card (World n)) ≤
      1/2 + ((2*k*B:ℕ):ℝ)/(2*((n-2*k-1:ℕ):ℝ)^2) := by
  classical
  let h : k+1 ≤ n := by omega
  let rule := capped ask B
  have budget (w : World n) : ∑ t : Fin rounds, (batch h rule t.val w).length ≤ B := by
    change (∑ t : Fin rounds, (rule t.val (run rule (simulator (labels h w)) t.val)).length) ≤ B
    rw [sum_fin_batch_lengths]
    exact capped_budget ask B _ rounds
  have bound := unseen_count h rule rounds B hr budget
  have ident : unseenWorlds (labels h) rule rounds =
      univ.biUnion (fun t : Fin rounds => badAt h rule t.val) := by
    ext w
    simp only [unseenWorlds, mem_filter, mem_univ, true_and, mem_biUnion, badAt]
    constructor
    · rintro ⟨t, ht, q, hq, hu⟩
      exact ⟨⟨t, ht⟩, q, hq, hu⟩
    · rintro ⟨t, q, hq, hu⟩
      exact ⟨t.val, t.isLt, q, hq, hu⟩
  apply success_fraction (labels h) rule output rounds hr s hs (n-2*k-1) B (by omega)
  simpa only [ident, pow_two] using bound

#print axioms capped_estimator_bound

/-- Uncurried form on the uniform hidden input distribution. This uses the
slightly weaker upper bound stated in the paper and can be averaged over
the algorithm's private randomness. -/
theorem capped_input_count {n k : ℕ} (hn : 2*k+1 < n)
    (ask : Rule (Cell n) ℚ) (output : Transcript (Cell n) ℚ → ℝ)
    (rounds B : ℕ) (hr : rounds ≤ 2*k) (s : ℝ)
    (hs : s < 1 / (4*(k:ℝ)*(k+1))) :
    ((univ.filter (fun i : Bool × World n =>
      |output (run (capped ask B) (fun _ => oracle (labels (by omega : k+1 ≤ n) i.2) i.1)
          rounds) - (if i.1 then 1/2 + 1/(2*(k:ℝ)*(k+1)) else 1/2)| ≤ s)).card : ℝ) ≤
      (1/2 + 2*(k:ℝ)*B/((n:ℝ)-2*k-1)^2) * Fintype.card (Bool × World n) := by
  classical
  let h : k+1 ≤ n := by omega
  let rule := capped ask B
  let good (i : Bool × World n) :=
    |output (run rule (fun _ => oracle (labels h i.2) i.1) rounds) -
      (if i.1 then 1/2 + 1/(2*(k:ℝ)*(k+1)) else 1/2)| ≤ s
  have hid : (univ.filter good).card =
      countCorrect (labels h) rule output false rounds (1/2) s +
      countCorrect (labels h) rule output true rounds (1/2+1/(2*(k:ℝ)*(k+1))) s := by
    have ones : (∑ i : Bool × World n, if good i then (1:ℕ) else 0) = (univ.filter good).card := by simp
    rw [← ones, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [add_comm]
    congr 1
  have H := capped_estimator_bound hn ask output rounds B hr s hs
  dsimp only at H
  have cardpos : (0:ℝ) < Fintype.card (World n) := by exact_mod_cast Fintype.card_pos
  have scaled := (div_le_iff₀ (by positivity)).mp H
  have hcast : ((n-2*k-1:ℕ):ℝ) = (n:ℝ)-2*k-1 := by
    rw [Nat.cast_sub (show 1 ≤ n-2*k by omega), Nat.cast_sub (show 2*k ≤ n by omega)]
    push_cast
    rfl
  rw [hcast] at scaled
  change ((univ.filter good).card : ℝ) ≤ _
  rw [hid]
  apply scaled.trans
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_right
  apply div_le_div_of_nonneg_left (by positivity) _ _
  · have hpos : (0:ℝ) < n-2*k-1 := by
      rw [← hcast]
      exact_mod_cast (show 0 < n-2*k-1 by omega)
    positivity
  · nlinarith [sq_nonneg ((n:ℝ)-2*k-1)]

#print axioms capped_input_count

end Paper01.Estimation
