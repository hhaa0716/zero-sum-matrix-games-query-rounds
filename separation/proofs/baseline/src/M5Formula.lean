import M5Pair
import Edge2StairRates

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}

open Filter BinaryReduction.WholeWindow

def HybridRate : Prop := ∀ {δ ρ : ℝ}, 0<δ → δ<1/4 → 0<ρ → ρ<1 → ∀ {j : ℕ}, 2≤j →
  ∃ (r : ℕ) (C : ℝ), 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ J, 0<J →
    ∀ rows cols : Finset (Fin n), (j=2 ∨ ((rows.card:ℝ) ≤ n/(log (log n))^2 ∧
      (cols.card:ℝ) ≤ n/(log (log n))^2)) →
      Can r (C*n*logN j n) ρ (fun (a:Grid n J) x => Hybrid δ rows cols (realGame (board a)) x)

def Upper (s : ℝ) (j : ℕ) :=
  ∃ (t : ℕ) (C : ℝ), 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D : InputClass,
    Complexity.Exact n D s t (C*n*logN j n)

theorem coarse (h : HybridRate) (k : ℕ) (s : ℝ) (hs : 1-1/(k+1:ℝ)<s) :
    Upper s (k+2) := by
  let δ := min (1/8) ((s*(k+1)-k)/12)
  let e := 1/(8*(2*k+3:ℝ))
  have gap : 0 < s*(k+1)-k := by
    have t : 1-s < 1/(k+1:ℝ) := by linarith
    rw [lt_div_iff₀ (by positivity)] at t
    linarith
  have hd : 0 < δ := by unfold δ;positivity
  have h1 : δ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have he : 0 < e := by unfold e; positivity
  have e1 : e < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
  have risk : e+((k+1:ℝ)*e+(k+1:ℝ)*e) ≤ 1/4 := by
    have hz : e*(8*(2*k+3:ℝ)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have b : (k+6*δ)/(k+1:ℝ) < s := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show δ ≤ (s*(k+1)-k)/12 from min_le_right _ _]
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/(s-(k+6*δ)/(k+1:ℝ)))
  have z := sub_pos.mpr b
  have jp : 0 < (J:ℝ) := lt_of_lt_of_le (by positivity) hJ.le
  have jt : (k+6*δ)/(k+1:ℝ)+2*(1/(J:ℝ)) ≤ s := by
    rw [← mul_div_assoc]
    have w : 2*1/(J:ℝ) < s-(k+6*δ)/(k+1:ℝ) :=
      (div_lt_iff₀ jp).mpr (by linarith [(div_lt_iff₀ z).mp hJ])
    linarith
  obtain ⟨r,C,hC,u⟩ := h hd h1 he e1 (by omega : 2 ≤ k+2)
  have rp : 0 < rate (2*δ) := by unfold rate;positivity
  refine ⟨r+(k+r+(k+r)),3*C+2*k*rate (2*δ),by positivity,?_⟩
  filter_upwards [u,ready (by positivity : 0<2*δ) he k,
    ((diverges (k+2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn hs' hl
  intro _ D
  apply build D (Nat.cast_pos.mp jp) _ hC hl he hd hs' jt risk
  intro S ok
  apply hn J (Nat.cast_pos.mp jp) S S
  rcases ok with h0 | hS
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hS,hS⟩

theorem openCell (h : HybridRate) {L : ℕ} (hL : 0 < L) {s : ℝ}
    (hs : 1-1/(L:ℝ)<s) : Upper s (L+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  exact coarse h k s (by push_cast at hs;exact hs)

theorem stepPoint (h : HybridRate) {L : ℕ} (hL : 2 ≤ L) :
    Upper (1-1/(L:ℝ)) L := by
  obtain ⟨k,rfl⟩ : ∃ k, L=k+2 := ⟨L-2,by omega⟩
  apply coarse h
  push_cast
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

#print axioms openCell
#print axioms stepPoint
end
end Review.Stair
