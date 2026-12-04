import Endpoint14.LogicalSupport
import Endpoint14.DensityEstimate
import Endpoint14.PaperParameters

/-! The deterministic public interval for every physical row and column of
the two n-by-n inputs. Its endpoints use only the public parameters. -/
namespace Endpoint14.SquareDensity

open DensityEstimate Density Phase PrefixCount PhysicalTree SquareLayout Calibration PaperParameters
open scoped Classical

noncomputable section

private theorem half_quotient (n g : ℕ) (hg : 0 < g) :
    ((((n/2)/g : ℕ) : ℚ)) ≤ (n:ℚ)/(2*g) := by
  have bound : ((n/2)/g)*(2*g) ≤ n := calc
    _ = 2*(((n/2)/g)*g) := by ring
    _ ≤ 2*(n/2) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (n/2) g)
    _ ≤ n := by omega
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2*g)).mpr
  exact_mod_cast bound

theorem enclosed {a k R m g n : ℕ} (hn : 0 < n) (hg : 0 < g)
    (rf : Fintype.card (RowBase a k R g) ≤ n/2)
    (cf : Fintype.card (CoreCol a k m)+g ≤ n/2) (w : World a k R m) (b : Bool) :
    let K := Fintype.card (CoreCol a k m)
    let A := fun i j : Fin n => physical w b g (rowMap rf i) (colMap hg cf j)
    (∀ i, lo n K ≤ avg (A i) ∧ avg (A i) ≤ hi n K g) ∧
    (∀ j, lo n K ≤ avg (fun i => A i j) ∧ avg (fun i => A i j) ≤ hi n K g) := by
  classical
  apply paired_density_interval hn (withUnits (coreEntry w b) g)
    (logicalRow (.inl none) rf) (logicalCol hg cf) (.inl none,false) (.inr ⟨0,hg⟩,false)
  · intro r
    obtain ⟨i,rfl⟩ := logicalRow_surjective (.inl none) rf r
    change rowClass n (Fintype.card (CoreCol a k m)) g (LogicalSupport.board w b hg rf cf i)
    cases e : logicalRow (.inl none) rf i with
    | inl r =>
      exact Or.inl (LogicalSupport.core_row_support w b hg rf cf i r e)
    | inr u =>
      refine Or.inr ⟨?_,?_⟩
      · intro j he
        have nonneg := LogicalSupport.unit_row_nonneg w b hg rf cf i u e j
        rw [he] at nonneg
        norm_num [Entry.pay] at nonneg
      · rw [LogicalSupport.unit_row_support w b hg rf cf i u e]
        have bal : (balance (n/2-Fintype.card (CoreCol a k m)) g u : ℚ) ≤
            (((n/2)/g:ℕ):ℚ)+1 := by
          exact_mod_cast LogicalSupport.balance_le_div_add_one (n/2) (Fintype.card (CoreCol a k m)) g u
        exact bal.trans (add_le_add_left (half_quotient n g hg) 1)
  · intro c
    obtain ⟨j,rfl⟩ := logicalCol_surjective hg cf c
    exact LogicalSupport.column_support w b hg rf cf j

/-- The rational endpoints common to both inputs have precisely the
slack needed by the paper's real-valued density promise. -/
theorem paper_width {C x y η : ℝ} {n a k R m g cap : ℕ}
    (ok : Ready C x y η n a k R m g cap) :
    (hi n (Fintype.card (CoreCol a k m)) g : ℝ) -
      (lo n (Fintype.card (CoreCol a k m)) : ℝ) ≤ (1+η)/x := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) ok.dimension
  let K := Fintype.card (CoreCol a k m)
  have widthReal : (hi n K g : ℝ) - (lo n K : ℝ) ≤
      1/(2*(g:ℝ)) + 8*((K:ℝ)+8)/n := by
    have hw := (Rat.cast_le (K:=ℝ)).2 (width (n:=n) (K:=K) (g:=g) hn)
    push_cast at hw
    exact hw
  apply widthReal.trans
  simpa only [K,layout_cols_card] using ok.density

end
end Endpoint14.SquareDensity
