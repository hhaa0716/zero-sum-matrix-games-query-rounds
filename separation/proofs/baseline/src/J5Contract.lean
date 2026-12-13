import V2Tree
import Mathlib.Data.Finset.Lattice.Fold

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

variable {I : Type} [Fintype I] [Nonempty I]
def peak (f : I → ℝ) := univ.sup' univ_nonempty f
theorem get (f : I → ℝ) : ∃ i, f i = peak f := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i,e.symm⟩
theorem lePeak (f : I → ℝ) (i : I) : f i ≤ peak f := le_sup' f (mem_univ _)
theorem allPeak {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : peak f ≤ a :=
  sup'_le _ _ (fun i _ => h i)

theorem pair (g f : I → ℝ) :
    peak (fun i => g i + max (f i) 0) + peak (fun i => g i - max (f i) 0) ≤
       peak (fun i => g i + f i) + peak (fun i => g i - f i) := by
  obtain ⟨i,h⟩ := get (fun i => g i + max (f i) 0)
  obtain ⟨j,k⟩ := get (fun i => g i - max (f i) 0)
  rw [←h,←k]
  rcases le_total (f i) (f j) with e|e
  · have h := max_le_max e (le_refl (0:ℝ))
    linarith [lePeak (fun i => g i + f i) j,lePeak (fun i => g i - f i) i]
  · have h : max (f i) 0 - max (f j) 0 ≤ f i - f j := by
      simp only [max_def];split_ifs <;> linarith
    linarith [lePeak (fun i => g i + f i) i,lePeak (fun i => g i - f i) j]

abbrev Tape (M : ℕ) := Fin M → Bool
def rad (b : Bool) : ℝ := if b then 1 else -1
def signs (M : ℕ) := Law.joint (fun _ : Fin M => coin (1/2))
def score (S : Finset (Fin M)) (f : Fin M → I → ℝ) (a : Tape M) (i : I) :=
  ∑ k, rad (a k) * (if k ∈ S then max (f k i) 0 else f k i)

theorem contraction (f : Fin M → I → ℝ) (S : Finset (Fin M)) :
    (signs M).E (fun a => peak (score S f a)) ≤
    (signs M).E (fun a => peak (score ∅ f a)) := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert k S hk ih =>
    refine le_trans ?_ ih
    unfold signs
    rw [Law.fresh _ k,Law.fresh _ k (fun a => peak (score S f a))]
    apply Law.mono
    intro a
    let g (i : I) := ∑ j ∈ univ.erase k,
      rad (a j) * (if j ∈ S then max (f j i) 0 else f j i)
    have e (b : Bool) : score (insert k S) f (Function.update a k b) =
        fun i => g i + rad b * max (f k i) 0 := by
      funext i
      unfold score
      rw [← sum_erase_add _ _ (mem_univ k),Function.update_self,if_pos (mem_insert_self _ _)]
      apply congrArg (· + _)
      apply sum_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    have d (b : Bool) : score S f (Function.update a k b) =
        fun i => g i + rad b * f k i := by
      funext i
      unfold score
      rw [← sum_erase_add _ _ (mem_univ k),Function.update_self,if_neg hk]
      apply congrArg (· + _)
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [coin_e (by norm_num) (by norm_num),coin_e (by norm_num) (by norm_num)]
    simp only [e,d,rad,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul,←sub_eq_add_neg]
    linarith [pair g (f k)]

theorem contract (f : Fin M → I → ℝ) :
    (signs M).E (fun a => peak fun i => ∑ k, rad (a k) * max (f k i) 0) ≤
    (signs M).E (fun a => peak fun i => ∑ k, rad (a k) * f k i) := by
  have h := contraction f univ
  unfold score at h
  simpa using h

#print axioms contract
end
end J5Hull