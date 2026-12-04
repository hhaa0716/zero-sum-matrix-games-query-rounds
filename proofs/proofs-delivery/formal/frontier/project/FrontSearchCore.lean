import FrontBudget
import FrontSearchTransfer

/-! Asymptotic assembly for the separate strategy task. -/
namespace Paper01.FrontSearchCore
open Filter MeasureTheory BinaryReduction.WholeWindow
open Paper01.ValueQueryModel
noncomputable section

def mass (h L : ℕ) (s : ℝ) : ℝ := 1/((h:ℝ)*L+1)-2*h*s

theorem mass_pos (h L : ℕ) (hh : 0<h) (s : ℝ)
    (hs : s < 1/(2*(h:ℝ)*((h:ℝ)*L+1))) : 0 < mass h L s := by
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have hc : 0 < (h:ℝ)*L+1 := by positivity
  have lo := (lt_div_iff₀ (mul_pos (mul_pos (by norm_num) hp) hc)).mp hs
  apply sub_pos.mpr
  apply (lt_div_iff₀ hc).mpr
  nlinarith only [lo]

def Hard (h L m R : ℕ) (s : ℝ) (hm : 0<m) : Prop :=
  let n := (h*L+1)*m^L
  letI : NeZero n := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hm)).ne'⟩
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (A : W → MatrixInput n),
    (∀ w, Allowed .rational (A w)) ∧
    FrontTransfer.SearchHard A R s (1/((m:ℝ)^L*m)) (1/((m:ℝ)^L*mass h L s))

theorem step (h L : ℕ) (hh : 0<h) (hL : 0<L) (a s : ℝ) (ha : a<1/(L:ℝ))
    (hs : s<1/(2*(h:ℝ)*((h:ℝ)*L+1))) (R : ℕ) (q : ℕ→ℝ)
    (hq : FrontBudget.ExponentBudget a q)
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (runs : Family μ .rational .gap s R q)
    (boards : R ≤ h*L → ∀ m (hm : 2≤m), Hard h L m R s (by omega)) : h*L < R := by
  by_contra! hR
  have low := FrontBudget.eventual_collision (h*L+1) L (by omega) (by omega)
    a ha q hq (1/8) (by norm_num)
  have tail := FrontBudget.eventual_mass L (by omega) (mass h L s) (1/8)
    (mass_pos h L hh s hs) (by norm_num)
  obtain ⟨m,small,tiny,hm⟩ := (low.and (tail.and (eventually_ge_atTop (2:ℕ)))).exists
  let n := (h*L+1)*m^L
  have hn : 0<n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨W,fw,nw,A,bounded,hard⟩ := boards hR m hm
  let := fw
  let := nw
  apply FrontTransfer.impossible_search (n:=n) A R s _ _ bounded hard (μ n) (q n) _ (runs n hn)
  have order : ((⌈12*q ((h*L+1)*m^L)⌉₊:ℝ)) * (1/((m:ℝ)^L*m)) ≤
      2*(⌈12*q ((h*L+1)*m^L)⌉₊:ℝ)/((m:ℝ)^L*m) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Nat.cast_nonneg (α:=ℝ) ⌈12*q ((h*L+1)*m^L)⌉₊]
  change (⌈12*q ((h*L+1)*m^L)⌉₊:ℝ) * (1/((m:ℝ)^L*m)) + 1/((m:ℝ)^L*mass h L s) < 7/12
  linarith only [order.trans_lt small, tiny]

end
end Paper01.FrontSearchCore
