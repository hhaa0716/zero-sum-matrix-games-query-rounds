import GapEndProposal

/-! Finite one-phase expectation of the actual rejected/accepted outcome
law. The accepted local history is newest first. -/
namespace Paper01.GapEndPhaseRun
noncomputable section
open Finset GapEnd GapEndProposal

variable {n : ℕ} [NeZero n]

def advance (hp : Hist n) : Option (Fin n × Fin n) → Hist n
  | none => hp
  | some ij => ij :: hp

def phaseMean (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (f : Hist n → ℝ) : ℕ → Hist n → ℝ
  | 0, hp => f hp
  | b+1, hp => if m ≤ hp.length ∨ T ≤ hp.length + anchor.length then f hp else
      ∑ o, mass A t anchor hp o * phaseMean A t anchor T m f b (advance hp o)

theorem phase_const (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (c : ℝ) (b : ℕ) (hp : Hist n) :
    phaseMean A t anchor T m (fun _ => c) b hp = c := by
  induction b generalizing hp with
  | zero => rfl
  | succ b ih => simp only [phaseMean, ih, ←sum_mul, total, one_mul, ite_self]

theorem phase_mono (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    {f g : Hist n → ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hA : ∀ i j, 0 ≤ A i j)
    (hfg : ∀ hp, f hp ≤ g hp) (b : ℕ) (hp : Hist n) :
    phaseMean A t anchor T m f b hp ≤ phaseMean A t anchor T m g b hp := by
  induction b generalizing hp with
  | zero => exact hfg hp
  | succ b ih =>
    simp only [phaseMean]
    split
    · exact hfg hp
    · exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (nonneg _ _ ht ht' hA _ _ _)

omit [NeZero n] in
theorem phase_add (A : Board n) (t : ℝ) (anchor : Hist n) (T m : ℕ)
    (f g : Hist n → ℝ) (b : ℕ) (hp : Hist n) :
    phaseMean A t anchor T m (fun u => f u + g u) b hp =
      phaseMean A t anchor T m f b hp + phaseMean A t anchor T m g b hp := by
  induction b generalizing hp with
  | zero => rfl
  | succ b ih =>
    simp only [phaseMean]
    split <;> simp [ih,mul_add,sum_add_distrib]

omit [NeZero n] in
theorem length_advance (hp : Hist n) (o : Option (Fin n × Fin n)) :
    (advance hp o).length = hp.length + if o.isSome then 1 else 0 := by
  cases o <;> simp [advance]

theorem ws_advance (A : Board n) (t : ℝ) (anchor hp : Hist n)
    (o : Option (Fin n × Fin n)) (ht : 0 ≤ t) (ht' : t < 1) (hA : ∀ i j, 0 ≤ A i j) :
    ws A t (advance hp o ++ anchor) ≤ ws A t (hp++anchor) := by
  cases o with
  | none => exact le_rfl
  | some ij =>
    have h := rate_le_one A t ht ht' hA (hp++anchor) [ij]
    exact (div_le_one (ws_pos A t (hp++anchor))).mp h

end
end Paper01.GapEndPhaseRun
