import TightMWBasic
import TightPool
import TightCross

/-! Speculative binary multiplicative weights inside one prepaid submatrix. -/
namespace Paper01.TightBlock
open TightMW TightPool BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
abbrev Tape (k d : ℕ) := Fin k → (Seeds d × Seeds d)
variable {n k d : ℕ} [NeZero n]

def pick (p : Dist n) (a : Fin n → unitInterval) (z : Seeds d) : Fin n :=
  (first p a d z).getD (if hd : 0<d then label p (z ⟨0,hd⟩) else 0)

def acc (η : ℝ) (he : 0≤η) (k z : ℕ) : unitInterval :=
  ⟨(1+η)^(min z k)/(1+η)^k, by
    have h : 1 ≤ 1+η := by linarith
    constructor
    · positivity
    · apply (div_le_one (pow_pos (by linarith : 0<1+η) _)).2
      exact pow_le_pow_right₀ h (Nat.min_le_right _ _)⟩

def rowAcc (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k : ℕ)
    (h : Hist n) (i : Fin n) : unitInterval := acc η he k (rowScore A h i)

def colAcc (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k : ℕ)
    (h : Hist n) (j : Fin n) : unitInterval := acc η he k (colScore A h j)

def move (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k : ℕ) (p q : Dist n)
    (z : Seeds d × Seeds d) (h : Hist n) : Fin n × Fin n :=
  (pick p (rowAcc A η he k h) z.1, pick q (colAcc A η he k h) z.2)

def step (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k : ℕ) (p q : Dist n)
    (z : Seeds d × Seeds d) (h : Hist n) : Hist n := move A η he k p q z h :: h

def exec (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (p q : Dist n) (z : Tape k d) :
    ℕ → Hist n
  | 0 => []
  | t+1 => if ht : t<k then step A η he k p q (z ⟨t,ht⟩) (exec A η he p q z t)
                            else exec A η he p q z t

def block (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (p q : Dist n) (z : Tape k d) :
    Hist n := exec A η he p q z k

def candidates (p q : Dist n) (z : Tape k d) : Emp n (k*d) where
  rows v := let a := finProdFinEquiv.symm v; label p ((z a.1).1 a.2)
  cols v := let a := finProdFinEquiv.symm v; label q ((z a.1).2 a.2)

def bitBoard (A : BinaryReduction.FrontTwoBatch.Board n) : TightMW.Board n :=
  fun i j => decide (A (i,j)=1)

def liftRect (c : Emp n (k*d)) (M : Fin (k*d) → Fin (k*d) → ℚ) : TightMW.Board n :=
  fun i j => if hi : ∃ a, c.rows a=i then
    if hj : ∃ b, c.cols b=j then decide (M hi.choose hj.choose=1) else false else false

def selectFromRect (η : ℝ) (he : 0≤η) (p q : Dist n) (z : Tape k d)
    (M : Fin (k*d) → Fin (k*d) → ℚ) : Hist n :=
  block (liftRect (candidates p q z) M) η he p q z

theorem exec_length (A : TightMW.Board n) (η : ℝ) (he : 0≤η)
    (p q : Dist n) (z : Tape k d) {t : ℕ} (ht : t≤k) :
    (exec A η he p q z t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [exec, dif_pos (by omega : t<k)]
    simp only [step, List.length_cons, ih (by omega)]

theorem block_length (A : TightMW.Board n) (η : ℝ) (he : 0≤η)
    (p q : Dist n) (z : Tape k d) : (block A η he p q z).length=k :=
  exec_length A η he p q z (le_refl _)

theorem pick_local (p : Dist n) (a b : Fin n → unitInterval) (z : Seeds d)
    (same : ∀ i, a (label p (z i))=b (label p (z i))) :
    pick p a z = pick p b z := by
  simp only [pick,first_local p a b d z same]

theorem pick_mem (p : Dist n) (a : Fin n → unitInterval) (z : Seeds d) (hd : 0<d) :
    ∃ i, label p (z i) = pick p a z := by
  unfold pick
  cases h : first p a d z with
  | none => exact ⟨⟨0,hd⟩, by simp [hd]⟩
  | some j => exact first_mem p a d z j h

theorem rows_slot (p q : Dist n) (z : Tape k d) (t : Fin k) (v : Fin d) :
    (candidates p q z).rows (finProdFinEquiv (t,v))=label p ((z t).1 v) := by
  change label p ((z (finProdFinEquiv.symm (finProdFinEquiv (t,v))).1).1
      (finProdFinEquiv.symm (finProdFinEquiv (t,v))).2) = _
  rw [Equiv.symm_apply_apply]

theorem cols_slot (p q : Dist n) (z : Tape k d) (t : Fin k) (v : Fin d) :
    (candidates p q z).cols (finProdFinEquiv (t,v))=label q ((z t).2 v) := by
  change label q ((z (finProdFinEquiv.symm (finProdFinEquiv (t,v))).1).2
      (finProdFinEquiv.symm (finProdFinEquiv (t,v))).2) = _
  rw [Equiv.symm_apply_apply]

def supported (c : Emp n (k*d)) (h : Hist n) : Prop :=
  ∀ v ∈ h, (∃ i,c.rows i=v.1) ∧ (∃ j,c.cols j=v.2)

theorem exec_supported (A : TightMW.Board n) (η : ℝ) (he : 0≤η)
    (p q : Dist n) (z : Tape k d) (hd : 0<d) (t : ℕ) :
    supported (candidates p q z) (exec A η he p q z t) := by
  induction t with
  | zero => simp [exec,supported]
  | succ t ih =>
    rw [exec]
    split
    next ht =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · obtain ⟨i,hi⟩ := pick_mem p (rowAcc A η he k (exec A η he p q z t)) (z ⟨t,ht⟩).1 hd
        obtain ⟨j,hj⟩ := pick_mem q (colAcc A η he k (exec A η he p q z t)) (z ⟨t,ht⟩).2 hd
        exact ⟨⟨_, (rows_slot p q z ⟨t,ht⟩ i).trans hi⟩,
          ⟨_, (cols_slot p q z ⟨t,ht⟩ j).trans hj⟩⟩
      · exact ih v old
    next => exact ih

theorem exec_local (A B : TightMW.Board n) (η : ℝ) (he : 0≤η)
    (p q : Dist n) (z : Tape k d) (hd : 0<d)
    (agree : ∀ i j, A ((candidates p q z).rows i) ((candidates p q z).cols j) =
                    B ((candidates p q z).rows i) ((candidates p q z).cols j))
    (t : ℕ) : exec A η he p q z t = exec B η he p q z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [exec,exec]
    split
    next ht =>
      rw [← ih]
      let h := exec A η he p q z t
      have supp := exec_supported A η he p q z hd t
      have rowEq (i : Fin d) : rowScore A h (label p ((z ⟨t,ht⟩).1 i)) =
          rowScore B h (label p ((z ⟨t,ht⟩).1 i)) := by
        apply List.countP_congr
        intro v hv
        obtain ⟨j,hj⟩ := (supp v hv).2
        rw [← rows_slot p q z ⟨t,ht⟩ i, ← hj,agree]
      have colEq (j : Fin d) : colScore A h (label q ((z ⟨t,ht⟩).2 j)) =
          colScore B h (label q ((z ⟨t,ht⟩).2 j)) := by
        apply List.countP_congr
        intro v hv
        obtain ⟨i,hi⟩ := (supp v hv).1
        rw [← cols_slot p q z ⟨t,ht⟩ j, ← hi,agree]
      have rowPick := pick_local p (rowAcc A η he k h) (rowAcc B η he k h)
        (z ⟨t,ht⟩).1 (fun i => congrArg (acc η he k) (rowEq i))
      have colPick := pick_local q (colAcc A η he k h) (colAcc B η he k h)
        (z ⟨t,ht⟩).2 (fun j => congrArg (acc η he k) (colEq j))
      change ((_,_) :: h) = ((_,_) :: h)
      rw [rowPick,colPick]
    next => exact ih

theorem selectFromRect_actual (A : BinaryReduction.FrontTwoBatch.Board n)
    (η : ℝ) (he : 0≤η) (p q : Dist n) (z : Tape k d) (hd : 0<d) :
    selectFromRect η he p q z (TightCross.rect A (candidates p q z)) =
      block (bitBoard A) η he p q z := by
  apply exec_local _ _ _ _ _ _ _ hd
  intro i j
  let c := candidates p q z
  have ri : ∃ a, c.rows a=c.rows i := ⟨i,rfl⟩
  have cj : ∃ a, c.cols a=c.cols j := ⟨j,rfl⟩
  change liftRect c (TightCross.rect A c) (c.rows i) (c.cols j) = _
  rw [liftRect, dif_pos ri, dif_pos cj]
  simp only [TightCross.rect, ri.choose_spec, cj.choose_spec, bitBoard]
  rfl

#print axioms selectFromRect_actual

end
end Paper01.TightBlock
