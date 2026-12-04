import GapMaskProbe

/-! Exact scalar saddle values of two rational binary boards on the
actual layered polytopes. The weak board erases one privately indexed
entry. The supremum attainable by the column at the erased label is
precisely the final layer's mass cap. -/
namespace Paper01.GapMaskLocalValueBoard
open BinaryReduction.FrontTwoBatch FrontHistLocal
open Finset GapCutLocal GapMaskProbe Upper.DenseTransfer FrontBlind
open scoped Classical
noncomputable section

variable {n H : ℕ}

def strong (S : Set (Fin n)) (i : Fin n) : Board n :=
  fun a => if a.2 ∈ S ∨ a.1 = i then 1 else 0

def weak (S : Set (Fin n)) (i j : Fin n) : Board n :=
  fun a => if a = (i,j) then 0 else strong S i a

def background (S : Set (Fin n)) : Board n := fun a => if a.2 ∈ S then 1 else 0

/-- The entire complement of the wing can be supplied to the solver
before the first batch. It is identical for all hidden indices. -/
theorem strong_public_off (R S : Set (Fin n)) {i : Fin n} (hi : i ∈ R)
    (a : Cell n) (hoff : ¬(a.1 ∈ R ∧ a.2 ∉ S)) : strong S i a = background S a := by
  by_cases h : a.2 ∈ S
  · simp [strong,background,h]
  · have ne : a.1 ≠ i := fun e => hoff ⟨e ▸ hi,h⟩
    simp [strong,background,h,ne]

theorem weak_public_off (R S : Set (Fin n)) {i j : Fin n} (hi : i ∈ R) (hj : j ∉ S)
    (a : Cell n) (hoff : ¬(a.1 ∈ R ∧ a.2 ∉ S)) : weak S i j a = background S a := by
  have ne : a ≠ (i,j) := fun e => hoff (e ▸ ⟨hi,hj⟩)
  simpa [weak,ne] using strong_public_off R S hi a hoff

theorem agree_off (S : Set (Fin n)) (i j : Fin n) {a : Cell n} (ha : a ≠ (i,j)) :
    weak S i j a = strong S i a := by simp [weak,ha]

theorem strong_binary (S : Set (Fin n)) (i : Fin n) (a : Cell n) :
    strong S i a = 0 ∨ strong S i a = 1 := by
  unfold strong
  split <;> simp

theorem weak_binary (S : Set (Fin n)) (i j : Fin n) (a : Cell n) :
    weak S i j a = 0 ∨ weak S i j a = 1 := by
  by_cases h : a = (i,j)
  · simp [weak,h]
  · rw [agree_off _ _ _ h]
    exact strong_binary _ _ _

private theorem pure_local {P : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    (mon : Monotone P) {i : Fin n} (hi : i ∈ P 0) (hb : ∀ k, 0 ≤ b k) :
    atom i 1 ∈ poly P b := by
  have h := blend_mem mon hi i (t:=0) (by norm_num) (by norm_num) hb
  have eq : blend i i 0 = atom i 1 := by funext k; simp [blend,atom]
  rwa [eq] at h

private theorem mass (P : Fin (H+1) → Set (Fin n)) {b : Fin (H+1) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ poly P b) {j : Fin n} (hj : j ∉ P (Fin.last H)) :
    x j ≤ b (Fin.last H) := by
  apply le_trans _ (hx.2 (Fin.last H))
  apply single_le_sum (f:=x) (fun k _ => hx.1.1 k)
  simpa using hj

private theorem atom_dot (i : Fin n) (z : ℝ) (f : Fin n → ℝ) :
    dot (atom i z) f = z*f i := by simp [dot,atom,ite_mul]

private theorem blend_dot (i j : Fin n) (z : ℝ) (f : Fin n → ℝ) :
    dot (blend i j z) f = (1-z)*f i+z*f j := by
  unfold blend
  rw [dot_add_weights,atom_dot,atom_dot]

/-- Every restricted saddle certificate for the strong board has value one. -/
theorem strong_w {P Q : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    (monP : Monotone P) (monQ : Monotone Q) {i j0 : Fin n}
    (hi : i ∈ P 0) (hj0 : j0 ∈ Q 0) (hb : ∀ k, 0 ≤ b k)
    (o : Result (mat (strong (Q (Fin.last H)) i)) P Q b) : o.w = 1 := by
  have row := o.rowUpper _ (pure_local monP hi hb)
  have col := o.colLower _ (pure_local monQ hj0 hb)
  have hc := monQ (Fin.zero_le (Fin.last H)) hj0
  simp only [pay,atom_dot,one_mul] at row col
  simp [dot,mat,strong,o.hy.1.2] at row
  simp [dot,mat,strong,hc,o.hx.1.2] at col
  exact le_antisymm col row

/-- Every restricted saddle certificate for the weak board has value
one minus the final cap, including the endpoint caps zero and one. -/
theorem weak_w {P Q : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    (monP : Monotone P) (monQ : Monotone Q) {i j j0 : Fin n}
    (hi : i ∈ P 0) (hj0 : j0 ∈ Q 0) (hj : j ∉ Q (Fin.last H))
    (b0 : 0 ≤ b (Fin.last H)) (b1 : b (Fin.last H) ≤ 1) (least : ∀ k, b (Fin.last H) ≤ b k)
    (o : Result (mat (weak (Q (Fin.last H)) i j)) P Q b) :
    o.w = 1-b (Fin.last H) := by
  let S := Q (Fin.last H)
  let β := b (Fin.last H)
  have hc : j0 ∈ S := monQ (Fin.zero_le (Fin.last H)) hj0
  have hne : j0 ≠ j := fun h => hj (h ▸ hc)
  have row := o.rowUpper _ (pure_local monP hi (fun k => b0.trans (least k)))
  have col := o.colLower _ (blend_mem monQ hj0 j b0 b1 least)
  have m := mass Q o.hy hj
  have core (r : Fin n) : mat (weak S i j) r j0 = 1 := by
    simp [mat,weak,strong,hc,hne]
  have zero (r : Fin n) : mat (weak S i j) r j = 0 := by
    by_cases h : r = i <;> simp [mat,weak,strong,h,hj,S]
  have hidden (k : Fin n) : mat (weak S i j) i k = 1 - (if k = j then 1 else 0) := by
    by_cases h : k = j <;> simp [mat,weak,strong,h]
  have lo : pay (mat (weak S i j)) (atom i 1) o.y = 1-o.y j := by
    rw [pay,atom_dot,one_mul]
    simp [dot,hidden,mul_sub,Finset.sum_sub_distrib,mul_ite,o.hy.1.2]
  have up : pay (mat (weak S i j)) o.x (blend j0 j β) = 1-β := by
    simp only [pay,blend_dot,core,zero,mul_one,mul_zero,add_zero]
    simp [dot,← Finset.sum_mul,o.hx.1.2]
  exact le_antisymm (col.trans_eq up) (by linarith [lo.symm.trans_le row])

#print axioms strong_w
#print axioms weak_w
end
end Paper01.GapMaskLocalValueBoard
