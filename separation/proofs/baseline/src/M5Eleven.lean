import M5Numbers
import Q5Eleven
import Q5Bounds

namespace Review.Fine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k : ℕ} {s e q g B H ρ α : ℝ}

open Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow

theorem theorem11 (ha : 0<α) (ha' : α<1/2) (hr : 0<ρ) (hr' : ρ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s g:ℝ, (n:ℝ)^(-α)≤s → s<1 →
      1≤g → g≤height n (time s) →
      ∃ R : ℕ, (R:ℝ) ≤ 300000*(1+(RoundBudget.star (W n (time s)):ℝ)-RoundBudget.star g)/s ∧
        ∀ D : InputClass, Solves n D R (C*n/s^2*g) ρ
          (fun A (x:ℝ) => |x-gameValue (realGame A)| ≤ s/2) := by
  let B := 100000/ρ
  have hb : 16 ≤ B := (le_div_iff₀ hr).mpr (by linarith)
  have bp : 0 < B := by linarith
  have limit : 2*(ρ/4)+30000/B ≤ ρ := by unfold B;field_simp;linarith
  refine ⟨4225*B^2,by positivity,?_⟩
  filter_upwards [available ha ha' hb,supply ha ha' (by positivity : 0<ρ/4)]
    with n av h
  intro _ s g hs hu hg hl
  have np := NeZero.pos n
  have sp : 0<s := lt_of_lt_of_le (by positivity) hs
  have p := av s hs hu g hg hl
  obtain ⟨op,seed,risk⟩ := h s hs hu
  obtain ⟨rd,cost,acc⟩ := bounds p sp hu
  refine ⟨_,rd,?_⟩
  intro D
  obtain ⟨J,hJ,small⟩ := grid_size (by positivity : 0<s/4)
  have ok := pilot11 p.tune hJ p.tp (stage_length p.lp p.tp).1
    (by positivity) p.np op seed p.count p.space p.ticket (p.accuracy risk limit)
  have gp := p.gp
  apply (ok.mono cost le_rfl (fun _ _ z => z)).solve (by positivity) D
  intro A hA x hx
  exact stable (approx hJ hA) hx (by linarith only [small,acc])

#print axioms theorem11
end
end Review.Fine
