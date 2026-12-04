import GuardPairPayoffs
import NearRiskCore

/-! Count deterministic successes on a pair of terminal board completions.
The collision event is charged separately from the density event; they need
not be independent. The value and search statements use the original
notions of correct output, with the requested closed error intervals. -/
namespace Paper01.PairRiskCore

open Finset NearModel Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section

variable {W : Type*} [Fintype W] {n : ℕ} [NeZero n]

private theorem bad_union (E D : Finset W) {β η : ℝ}
    (hE : (E.card:ℝ) ≤ β * Fintype.card W)
    (hD : (D.card:ℝ) ≤ η * Fintype.card W) :
    ((E ∪ D).card:ℝ) ≤ (β+η)*Fintype.card W := by
  calc
    _ ≤ (E.card:ℝ) + D.card := by exact_mod_cast card_union_le E D
    _ ≤ (β+η)*Fintype.card W := by rw [add_mul]; exact add_le_add hE hD

/-- A numerical output cannot pass both tests on a dense good world. -/
theorem value_disjoint (A : Bool → W → Fin n → Fin n → ℚ) (out : Bool → W → ℝ)
    (s β η : ℝ) (E D : Finset W)
    (hE : (E.card:ℝ) ≤ β * Fintype.card W)
    (hD : (D.card:ℝ) ≤ η * Fintype.card W)
    (agree : ∀ w, w ∉ E → out false w = out true w)
    (sep : ∀ w, w ∉ D → ∀ z : ℝ, Good (A false w) (s/2) .value z →
        ¬ Good (A true w) (s/2) .value z) :
    ((univ.filter (fun z : Bool × W => Good (A z.1 z.2) (s/2) .value (out z.1 z.2))).card:ℝ)
      ≤ (1/2 + β + η) * Fintype.card (Bool × W) := by
  rw [add_assoc (1/2:ℝ)]
  apply NearRiskCore.bit_bound (E ∪ D) (fun b w => Good (A b w) (s/2) .value (out b w)) (β+η) (bad_union E D hE hD)
  intro w safe weak strong
  have eq := agree w (fun he => safe (mem_union_left _ he))
  exact sep w (fun hd => safe (mem_union_right _ hd)) _ weak (eq.symm ▸ strong)

/-- Only one of the estimates on the two boards can be correct once the
transcripts coincide and the values are strictly more than s apart. -/
theorem value (A : Bool → W → Fin n → Fin n → ℚ) (out : Bool → W → ℝ)
    (s β η : ℝ) (E D : Finset W)
    (hE : (E.card:ℝ) ≤ β * Fintype.card W)
    (hD : (D.card:ℝ) ≤ η * Fintype.card W)
    (agree : ∀ w, w ∉ E → out false w = out true w)
    (separate : ∀ w, w ∉ D →
      s < gameValue (fun i j => (A true w i j:ℝ)) -
            gameValue (fun i j => (A false w i j:ℝ))) :
    ((univ.filter (fun z : Bool × W => Good (A z.1 z.2) (s/2) .value (out z.1 z.2))).card:ℝ)
      ≤ (1/2 + β + η) * Fintype.card (Bool × W) := by
  rw [add_assoc (1/2:ℝ)]
  apply NearRiskCore.bit_bound (E ∪ D) (fun b w => Good (A b w) (s/2) .value (out b w)) (β+η) (bad_union E D hE hD)
  intro w safe weak strong
  have eq := agree w (fun he => safe (mem_union_left _ he))
  have sep := separate w (fun hd => safe (mem_union_right _ hd))
  change |out false w - gameValue (fun i j => (A false w i j:ℝ))| ≤ s/2 at weak
  change |out true w - gameValue (fun i j => (A true w i j:ℝ))| ≤ s/2 at strong
  have low := (abs_le.mp strong).1
  have high := (abs_le.mp weak).2
  linarith

/-- On a single strong board a successful strategy must see the hidden G,
up to the collision and density exceptions. -/
theorem gap (A : W → Fin n → Fin n → ℚ) (out sim : W → Output .gap n)
    (s β η τ c : ℝ) (E D : Finset W) (G : W → Finset (Fin n))
    (hE : (E.card:ℝ) ≤ β * Fintype.card W)
    (hD : (D.card:ℝ) ≤ η * Fintype.card W)
    (heavy :
      ((univ.filter (fun w : W => c ≤ ∑ i ∈ G w, (sim w).1.weight i)).card:ℝ)
        ≤ τ * Fintype.card W)
    (agree : ∀ w, w ∉ E → sim w = out w)
    (forced : ∀ w, w ∉ D → Good (A w) s .gap (out w) →
      c ≤ ∑ i ∈ G w, (out w).1.weight i) :
    ((univ.filter (fun w : W => Good (A w) s .gap (out w))).card:ℝ)
      ≤ (β + η + τ) * Fintype.card W := by
  apply NearRiskCore.search_bound (E ∪ D) _ _ (β+η) τ (bad_union E D hE hD) heavy
  intro w good safe
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [agree w (fun he => safe (mem_union_left _ he))]
  exact forced w (fun hd => safe (mem_union_right _ hd)) good

#print axioms value
#print axioms gap
end
end Paper01.PairRiskCore

