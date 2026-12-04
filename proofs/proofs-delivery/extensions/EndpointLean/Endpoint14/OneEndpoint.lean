import Endpoint14.OneLower
import Endpoint14.OneParameters
import Endpoint14.SquareAdmissible

/-! The two-entry class already requires many batches on a subclass in
which each logical column has exactly one positive entry and all other
entries are zero. The independent prefix word selects an entire labeled
child group at each step. -/
namespace Endpoint14.OneEndpoint

open Phase SquareAdmissible OneBoard OnePhysical OneDelayed OneLower OneParameters
open Paper01.Adaptive ReplayPhase MeasureTheory ParameterBridge Filter
open scoped Classical
universe u

def phase {n : ℕ} (i : Fin n) : Bool := decide (i.val % 2 = 1)

structure Allowed {n : ℕ} (rr cc : Fin (n/2)) (A : SquareAdmissible.Matrix n) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  one_positive : ∃ hit : Fin (n/2) → Fin (n/2), ∀ i j p q,
    A (SquareLayout.pairIndex i p) (SquareLayout.pairIndex j q) =
      bit (if i = hit j then .pos else .zero) p q
  extraRow : ∀ i, n/2 ≤ i.val/2 → ∀ j, A i j = A (SquareLayout.pairIndex rr false) j
  extraCol : ∀ j, n/2 ≤ j.val/2 → ∀ i, A i j = A i (SquareLayout.pairIndex cc false)
  flips : ∀ j, (∑ i, if A i j ≠ bit .zero (phase i) (phase j) then 1 else (0:ℕ)) ≤ 1

private theorem paired_phase {n : ℕ} {A : Type} (f : Fin (n/2) → A) (pad : A)
    (i : Fin n) : (SquareLayout.paired f (pad,false) i).2 = phase i := by
  by_cases h : i.val/2 < n/2
  · simp [SquareLayout.paired,h,phase]
  · obtain ⟨odd,last⟩ := (SquareLayout.unpaired_iff_last i).1 (Nat.le_of_not_gt h)
    have even : i.val % 2 ≠ 1 := by omega
    simp [SquareLayout.paired,h,phase,even]

noncomputable section

theorem finite_hard {C x y : ℝ} {n k R m cap : ℕ}
    (ok : OneParameters.Ready C x y n k R m cap) :
    ∃ rr cc, LowerFor.{u} n C x (k+1) (Allowed rr cc) := by
  classical
  have hM : 0 < m := (by decide : 0 < 2).trans_le ok.alphabet
  let dummy : OneBoard.Col k m := (fun _ => ⟨0,hM⟩,0)
  have rf : Fintype.card (Option (OneBoard.Row k R)) ≤ n/2 := by
    rw [OnePhysical.row_card]
    exact ok.rowSpace
  have cf : Fintype.card (OneBoard.Col k m) ≤ n/2 := by
    rw [OnePhysical.col_card]
    exact ok.colSpace
  let rp := OnePhysical.rowMap rf
  let cp := OnePhysical.colMap dummy cf
  let M (b : Bool) (w : World k R m) := matrix (slots w) (secret w) b rp cp
  obtain ⟨rr,cc,hel,her⟩ := padding_copies dummy rf cf
  have permitted (b : Bool) (w : World k R m) : Allowed rr cc (M b w) := by
    refine ⟨matrix_binary (slots w) (secret w) b rp cp,?_,?_,?_,?_⟩
    · choose hits assign using fun j : Fin (n/2) =>
        logical_single (slots w) (secret w) b rf (SquareLayout.logicalRow dummy cf j)
      refine ⟨hits,?_⟩
      intro i j p q
      change binaryBoard (extBoard (slots w) (secret w) b)
        (OnePhysical.rowMap rf (SquareLayout.pairIndex i p))
        (OnePhysical.colMap dummy cf (SquareLayout.pairIndex j q)) = _
      simp only [OnePhysical.rowMap,OnePhysical.colMap,SquareLayout.paired_pairIndex,binaryBoard,assign j i]
    · intro i odd j
      exact congrArg (fun r => binaryBoard (extBoard (slots w) (secret w) b) r (cp j)) (hel i odd)
    · intro j odd i
      exact congrArg (fun c => binaryBoard (extBoard (slots w) (secret w) b) (rp i) c) (her j odd)
    · intro j
      have h := column_flips (slots w) (secret w) b rf cp j
      simpa only [M,rp,cp,OnePhysical.rowMap,OnePhysical.colMap,paired_phase] using h
  have val (b : Bool) (w : World k R m) : HiddenPath.HasValue (M b w) (value k b) :=
    square_value ok.alphabet (slots w) (secret w) b dummy rf cf
  refine ⟨rr,cc,?_⟩
  intro Ω _ μ _ ask out rounds early good
  have per (b : Bool) (w : World k R m) := good (M b w) (permitted b w) _ (val b w)
  choose S meas win correct using (fun b w => (per b w).1)
  have gap : 2*(1/(2*x)) < (value k false : ℝ) - (value k true : ℝ) := by
    have e := congrArg (fun r : ℚ => (r:ℝ)) (value_gap k)
    push_cast at e
    rw [e]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ok.accuracy
  obtain ⟨b,w,cost⟩ := expected_purchases μ rp cp ask out rounds cap early ok.capPos ok.buckets hM
    ok.conflict (fun z => (value k z:ℝ)) (1/(2*x)) gap S meas win correct
    (fun b w => (per b w).2.1 cap) (fun b w => (per b w).2.2)
  exact ⟨M b w,_,permitted b w,val b w,ok.budget.trans_lt cost⟩

/-- The dimension threshold precedes the randomized algorithm. Both
copies in odd dimension and the parity checkerboard are public. -/
theorem one_positive_lower_uniform (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (T : ℕ) (rr cc : Fin (n/2)),
      logSize n / (64*logLogSize n) ≤ (T:ℝ) ∧
      LowerFor.{u} n C (logSize n) T (Allowed rr cc) := by
  apply Filter.eventually_atTop.mp
  filter_upwards [OneParameters.paper_parameters C hC] with n ok
  obtain ⟨rr,cc,lower⟩ := finite_hard.{u} ok
  exact ⟨_,rr,cc,ok.timeLower,lower⟩

end
end Endpoint14.OneEndpoint
