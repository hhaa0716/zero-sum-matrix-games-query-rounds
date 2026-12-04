import TightMWBasic
import TightPool
import TightCross

/-! Block-boundary data: public action history and cumulative gains recovered
from the complete lines purchased at the end of each block. -/
namespace Paper01.TightState
noncomputable section
open TightMW BinaryReduction.FrontTwoBatch
open scoped Classical
variable {n k : ℕ} [NeZero n]

structure S (n : ℕ) where
  hist : Hist n
  rowCount : Fin n → ℕ
  colCount : Fin n → ℕ

def start (n : ℕ) : S n := ⟨[], 0, 0⟩

def norm (η : ℝ) (he : 0≤η) (c : Fin n → ℕ) : TightPool.Dist n :=
  let W := fun i => (1+η)^(c i)
  let sumW := ∑ i, W i
  have hW : ∀ i, 0<W i := fun i => pow_pos (by linarith) _
  have h : 0<sumW := Finset.sum_pos (fun i _ => hW i) Finset.univ_nonempty
  ⟨fun i => W i/sumW, (fun i => (div_pos (hW i) h).le), by
    rw [← Finset.sum_div]; exact div_self h.ne'⟩

def rowAnchor (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (h : Hist n) :
    TightPool.Dist n := norm η he (rowScore A h)

def colAnchor (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (h : Hist n) :
    TightPool.Dist n := norm η he (colScore A h)

theorem rowAnchor_val (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (h : Hist n) (i : Fin n) :
    (rowAnchor A η he h).val i = rowP A η h i := rfl

theorem colAnchor_val (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (h : Hist n) (j : Fin n) :
    (colAnchor A η he h).val j = colP A η h j := rfl

def fromHist (A : TightMW.Board n) (h : Hist n) : S n :=
  ⟨h,rowScore A h,colScore A h⟩

omit [NeZero n] in
theorem start_eq (A : TightMW.Board n) : start n = fromHist A [] := rfl

def atIndex (k : ℕ) (h : Hist n) (i : Fin k) : Fin n × Fin n :=
  h[i.val]?.getD (0,0)

theorem ofFn_atIndex (h : Hist n) (hk : h.length=k) :
    List.ofFn (atIndex k h) = h := by
  subst k
  calc
    _ = List.ofFn (fun i : Fin h.length => h[i.val]) := by
      congr 1
      funext i
      simp [atIndex, i.isLt]
    _ = h := List.ofFn_getElem

def chosen (k : ℕ) (h : Hist n) : Emp n k :=
  ⟨fun i => (atIndex k h i).1, fun i => (atIndex k h i).2⟩

def update (s : S n) (h : Hist n)
    (rows : Fin k → Fin n → ℚ) (cols : Fin n → Fin k → ℚ) : S n :=
  ⟨h ++ s.hist,
    fun i => (List.ofFn (fun u => decide (cols i u = 1))).countP id + s.rowCount i,
    fun j => (List.ofFn (fun u => !(decide (rows u j = 1)))).countP id + s.colCount j⟩

private theorem counts {α : Type} (f : Fin k → α) (p : α → Bool) :
    (List.ofFn f).countP p = (List.ofFn (fun i => p (f i))).countP id := by
  change _ = (List.ofFn (p ∘ f)).countP id
  rw [←List.map_ofFn (f:=f) (g:=p), List.countP_map]
  rfl

def asBit (A : BinaryReduction.FrontTwoBatch.Board n) : TightMW.Board n :=
  fun i j => decide (A (i,j)=1)

theorem update_lines (A : BinaryReduction.FrontTwoBatch.Board n) (g h : Hist n)
    (hk : h.length=k) :
    update (fromHist (asBit A) g) h
      (TightCross.rowLines A (chosen k h)) (TightCross.colLines A (chosen k h)) =
    fromHist (asBit A) (h++g) := by
  unfold update fromHist
  congr 1
  · funext i
    change _ + _ = List.countP (fun ij => asBit A i ij.2) (h++g)
    rw [List.countP_append]
    congr 1
    exact ((counts (atIndex k h) (fun ij => asBit A i ij.2)).symm).trans
      (congrArg (List.countP (fun ij => asBit A i ij.2)) (ofFn_atIndex h hk))
  · funext j
    change _ + _ = List.countP (fun ij => !(asBit A ij.1 j)) (h++g)
    rw [List.countP_append]
    congr 1
    exact ((counts (atIndex k h) (fun ij => !(asBit A ij.1 j))).symm).trans
      (congrArg (List.countP (fun ij => !(asBit A ij.1 j))) (ofFn_atIndex h hk))

end
end Paper01.TightState

