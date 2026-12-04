import GapMaskProbe

/-! A strong and a weak board fixed independently of all random sampling.
Outside one target column both are entirely public. Inside that column
only the hidden row class distinguishes the two boards. -/
namespace Paper01.GapMaskRandomBoard
open BinaryReduction.FrontTwoBatch FrontHistLocal
open Finset GapCutLocal GapMaskProbe Upper.DenseTransfer FrontBlind
open scoped Classical
noncomputable section

variable {n m H : ℕ}

def strong (tag : Fin n → Fin m) (g : Fin m) (j : Fin n) : Board n :=
  fun a => if a.2 ≠ j ∨ tag a.1 = g then 1 else 0

def weak (j : Fin n) : Board n := fun a => if a.2 = j then 0 else 1

def ones (n : ℕ) : Board n := fun _ => 1

theorem strong_off (tag : Fin n → Fin m) (g : Fin m) (j : Fin n)
    (a : Cell n) (hj : a.2 ≠ j) : strong tag g j a = ones n a := by
  simp [strong,ones,hj]

theorem weak_off (j : Fin n) (a : Cell n) (hj : a.2 ≠ j) :
    weak j a = ones n a := by simp [weak,ones,hj]

theorem agree_off (tag : Fin n → Fin m) (g : Fin m) (j : Fin n) (a : Cell n)
    (h : ¬(tag a.1 = g ∧ a.2 = j)) : strong tag g j a = weak j a := by
  by_cases hc : a.2 = j
  · have nt : tag a.1 ≠ g := fun eq => h ⟨eq,hc⟩
    simp [strong,weak,hc,nt]
  · simp [strong,weak,hc]

theorem strong_binary (tag : Fin n → Fin m) (g : Fin m) (j : Fin n) (a : Cell n) :
    strong tag g j a = 0 ∨ strong tag g j a = 1 := by unfold strong; split <;> simp

theorem weak_binary (j : Fin n) (a : Cell n) : weak j a = 0 ∨ weak j a = 1 := by
  unfold weak
  split <;> simp

private theorem dot_atom (i : Fin n) (z : ℝ) (f : Fin n → ℝ) :
    dot (atom i z) f = z*f i := by simp [dot,atom,ite_mul]

private theorem dot_blend (i j : Fin n) (z : ℝ) (f : Fin n → ℝ) :
    dot (blend i j z) f = (1-z)*f i+z*f j := by
  unfold blend
  rw [dot_add_weights,dot_atom,dot_atom]

private theorem dot_bound {z f : Fin n → ℝ} {c : ℝ} (hs : z ∈ stdSimplex ℝ (Fin n))
    (bound : ∀ k, f k ≤ c) : dot z f ≤ c := by
  calc
    dot z f ≤ ∑ k, z k * c :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (bound k) (hs.1 k))
    _ = c := by rw [← sum_mul,hs.2,one_mul]

theorem strong_w (tag : Fin n → Fin m) (g : Fin m) (j : Fin n)
    {P Q : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    (monP : Monotone P) (hit : ∃ i ∈ P 0, tag i = g) (hb : ∀ k, 0 ≤ b k)
    (o : Result (mat (strong tag g j)) P Q b) : o.w = 1 := by
  obtain ⟨i,hi,tagi⟩ := hit
  have row := o.rowUpper _ (blend_mem monP hi i (t:=0) (by norm_num) (by norm_num) hb)
  have lower : 1 ≤ o.w := by
    rw [pay,dot_blend] at row
    simpa [mat,strong,tagi,dot,o.hy.1.2] using row
  apply le_antisymm _ lower
  apply (o.colLower _ o.hy).trans
  apply dot_bound o.hx.1
  intro r
  apply dot_bound o.hy.1
  intro c
  rcases strong_binary tag g j (r,c) with zero | one
  · simp [mat,zero]
  · simp [mat,one]

theorem weak_w (j : Fin n) {P Q : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    {β : ℝ} (monQ : Monotone Q) (nc : (Q 0).Nonempty) (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hle : ∀ k, β ≤ b k) (o : Result (mat (weak j)) P Q b) :
    o.w ≤ 1-β := by
  obtain ⟨j₀,hj₀⟩ := nc
  apply (o.colLower _ (blend_mem monQ hj₀ j h0 h1 hle)).trans
  apply dot_bound o.hx.1
  intro r
  rw [dot_blend]
  by_cases h : j₀ = j
  · subst j₀
    simp [mat,weak,sub_nonneg.mpr h1]
  · simp [mat,weak,h]

#print axioms strong_w
#print axioms weak_w
end
end Paper01.GapMaskRandomBoard
