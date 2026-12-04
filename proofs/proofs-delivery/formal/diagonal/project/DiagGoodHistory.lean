import DiagTrialEnd
import FrontHistInvariant

/-! Past good rounds are preserved when the public record grows. Both the
surrogate and the reported certificate use only this record. -/
namespace Paper01.DiagGoodHistory
open Upper.IntervalSolver FrontHistory DiagTrialEnd FrontTwoRate
noncomputable section
variable {n : ℕ} [NeZero n]

def Inv (A : Fin n → Fin n → ℝ) (a e v : ℝ) (t : ℕ) (h : Hist n) : Prop :=
  Observed A h t ∧ ∀ i<t, Excludes A a e v h i (h.xs i) (h.ys i)

theorem init (A : Fin n → Fin n → ℝ) (a e v : ℝ) : Inv A a e v 0 (empty n) := by
  constructor <;> intro i hi <;> omega

theorem step {A : Fin n → Fin n → ℝ} {a e v : ℝ} {t : ℕ} {h : Hist n}
    (inv : Inv A a e v t h) (ex ey : Mix (Fin n)) (rows cols : Fin n → ℝ)
    (r : ∀ i, rows i = mean ey (A i)) (c : ∀ j, cols j = mean ex (fun i => A i j))
    (new : Excludes A a e v h t ex ey) :
    Inv A a e v (t+1) (put h t ex ey rows cols) := by
  have p := put_prefix t h ex ey rows cols
  obtain ⟨xt,yt,rt,ct⟩ := put_here h t ex ey rows cols
  constructor
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with old | rfl
    · obtain ⟨x,y,rj,cj⟩ := p j old
      simpa only [←x,←y,←rj,←cj] using inv.1 j old
    · simpa only [xt,yt,rt,ct] using And.intro r c
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with old | rfl
    · obtain ⟨x,y,_,_⟩ := p j old
      rw [←x,←y]
      exact (excludes_prefix (prefix_restrict old.le p)).mp (inv.2 j old)
    · rw [xt,yt]
      exact (excludes_prefix p).mp new

theorem terminal (A : Fin n → Fin n → ℝ) (a e v : ℝ) (ha : 0<a) (he : 0<e)
    (h : Hist n) (inv : Inv A a e v (DiagTwoRate.inner a e) h) :
    FrontGrid.Good A v e (output h (DiagTwoRate.inner a e) v e) :=
  finish_trial A a e v ha he h inv.1 inv.2

#print axioms terminal
end
end Paper01.DiagGoodHistory
