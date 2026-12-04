import ExceptionOriginal

/-! The feasible worst-input expected fees for maximum-matching witnesses in
the exceptional-column graph family. A rule uses its private tape and the
previous address-list transcript, and is fixed before the input is chosen. -/
namespace Paper01.Graph.ExceptionBudget
open MeasureTheory Paper01.Adaptive HiddenSearch.ExceptionGraph
open HiddenSearch.ExceptionGraph.Original
open Finset
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n

def Feasible {n : ℕ} (d b : ℕ) (H : Finset (Fin n)) (p Q : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (ask : Ω → Rule (Cell n) Bool) (out : Ω → Transcript (Cell n) Bool → Finset (Cell n)),
  ∀ G : Cell n → Bool, Admissible d H G →
    let history := fun w => run (ask w) (fun _ => G) b
    let good := {w | Maximum G (out w (history w))}
    let cost := fun w => (paid (history w) : ℝ)
    Integrable cost μ ∧ (∫ w, cost w ∂μ) ≤ Q ∧ MeasurableSet good ∧ p ≤ μ.real good

def budgets {n : ℕ} (d b : ℕ) (H : Finset (Fin n)) (p : ℝ) : Set ℝ :=
  {Q | Feasible d b H p Q}

def optimum {n : ℕ} (d b : ℕ) (H : Finset (Fin n)) (p : ℝ) : ℝ :=
  sInf (budgets d b H p)

/-- A common numerical lower bound for every feasible rule, with measurability
and integrability required just for the actual admissible inputs. -/
theorem feasible_lower {n d b : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty) (hd : d < n)
    (hb : 0 < b) {p Q : ℝ} (hQ : Feasible d b H p Q) :
    ((b:ℝ)+1)/(2*b)*(p*(((n:ℝ)-d)*H.card)-1) ≤ Q := by
  classical
  obtain ⟨Ω, ms, μ, hμ, ask, out, h⟩ := hQ
  let := ms
  let := hμ
  obtain ⟨pub, _, hpub⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (by simpa using hd.le)
  have hcols : pub.card < Fintype.card (Fin n) := by simpa [hpub] using hd
  have hn : (candidateCells pub H).Nonempty := by
    rw [← card_pos, candidate_count, Fintype.card_fin, hpub]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hd) (card_pos.mpr hH)
  have hall (G : Cell n → Bool) (hg : Admissible pub.card H G) := h G (hpub ▸ hg)
  obtain ⟨G, hG, hl⟩ := all_inputs_matching_lower μ pub H hcols hn hb ask out p
    (fun G hg => (hall G hg).1)
    (fun G hg => (hall G hg).2.2.1) (fun G hg => (hall G hg).2.2.2)
  have he := hl.trans ((hall G hG).2.1)
  simpa only [Fintype.card_fin, hpub, Nat.cast_mul, Nat.cast_sub hd.le] using he

theorem bounded_below {n d b : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty)
    (hd : d < n) (hb : 0 < b) (p : ℝ) : BddBelow (budgets d b H p) :=
  ⟨_, fun _ hq => feasible_lower H hH hd hb hq⟩

#print axioms feasible_lower
end
end Paper01.Graph.ExceptionBudget

