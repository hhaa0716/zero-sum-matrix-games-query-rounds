import Edge2Base
import Mathlib.Data.Sym.Card

/-! A second-moment empirical approximation. The samples are later counted
as multisets, retaining only the empirical probabilities. -/
namespace Edge2
open Finset
noncomputable section
variable {α : Type} [Fintype α] {n m l : ℕ}

theorem E_sum {ι : Type} (P : α → ℝ) (S : Finset ι) (F : ι → α → ℝ) :
    E P (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, E P (F i) := by
  simp only [E,mul_sum]; rw [sum_comm]

def iid (l : ℕ) (P : α → ℝ) : (Fin l → α) → ℝ := product (fun _ => P)
theorem iidDist (l : ℕ) {P : α → ℝ} (h : Dist P) : Dist (iid l P) :=
  productDist (fun _ => h)

theorem coord (P f : α → ℝ) (h : Dist P) (i : Fin l) :
    E (iid l P) (fun z => f (z i)) = E P f := by
  let a (k : Fin l) (x : α) := if k=i then f x else 1
  have e : (fun z => f (z i)) = product a := by
    funext z; simp [product,a]
  rw [e,iid,productE,prod_eq_single_of_mem i (mem_univ i)]
  · simp [a]
  · intro k _ hk
    simp only [a,if_neg hk,h.const]

theorem pair {P f : α → ℝ} (_h : Dist P) (hf : E P f = 0) {i j : Fin l} (ne : i ≠ j) :
    E (iid l P) (fun z => f (z i)*f (z j)) = 0 := by
  let a (k : Fin l) (x : α) := (if k=i then f x else 1)*(if k=j then f x else 1)
  have e : (fun z => f (z i)*f (z j)) = product a := by
    funext z
    simp only [product,a,prod_mul_distrib]
    simp
  rw [e,iid,productE]
  exact prod_eq_zero (mem_univ i) (by simp [a,ne,hf])

theorem variance {P f : α → ℝ} (h : Dist P) (hf : E P f = 0) (l : ℕ) :
    E (iid l P) (fun z => (∑ i, f (z i))^2) =
      l * E P (fun x => (f x)^2) := by
  let F (i j : Fin l) (z : Fin l → α) := f (z i) * f (z j)
  have e (z : Fin l → α) : (∑ i, f (z i))^2 = ∑ i, ∑ j, F i j z := by
    rw [sq,sum_mul_sum]
  simp only [e]
  rw [E_sum (iid l P) univ (fun i z => ∑ j, F i j z)]
  have inner (i : Fin l) :
      E (iid l P) (fun z => ∑ j, F i j z) = E P (fun x => f x ^ 2) := by
    rw [E_sum (iid l P) univ (F i),sum_eq_single_of_mem i (mem_univ i)]
    · rw [← coord P (fun x => f x ^ 2) h i]
      simp only [F,sq]
    · exact fun j _ ne => pair h hf (Ne.symm ne)
  simp only [inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def avg (l : ℕ) (f : α → ℝ) (z : Fin l → α) := (∑ i, f (z i))/(l:ℝ)
theorem cheb {P : α → ℝ} (h : Dist P) (hl : 0 < l) {δ : ℝ} (hd : 0 < δ)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    E (iid l P) (fun z => flag (δ ≤ |avg l f z - E P f|)) ≤ 1/(l*δ^2) := by
  let a := E P f
  let g := fun x => f x - a
  have ha : 0 ≤ a := h.nn (fun x => (hf x).1)
  have hb : a ≤ 1 := (h.mono fun x => (hf x).2).trans_eq (h.const _)
  have ez : E P g = 0 := by unfold g;rw [E_sub,h.const];exact sub_self _
  have eg : E P (fun x => g x ^ 2) ≤ 1 := by
    apply le_trans _ (h.const 1).le
    apply h.mono
    intro x
    unfold g
    nlinarith [(hf x).1,(hf x).2]
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have point (z : Fin l → α) :
      ((l:ℝ)*δ)^2 * flag (δ ≤ |avg l f z - E P f|) ≤ (∑ i, g (z i))^2 := by
    by_cases he : δ ≤ |avg l f z - E P f|
    · rw [flag_yes he,mul_one,← sq_abs (∑ i, g (z i))]
      have q : ∑ i, g (z i) = (l:ℝ)*(avg l f z-E P f) := by
        simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg,a]
        field_simp
      rw [q,abs_mul,abs_of_pos hl']
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he hl'.le) _
    · rw [flag_no he,mul_zero];exact sq_nonneg _
  have hh := (iidDist l h).mono point
  rw [E_scale,variance h ez] at hh
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hl'
  nlinarith only [hh,mul_le_mul_of_nonneg_left eg hl'.le]

def bag (z : Fin l → Fin n) : Sym (Fin n) l :=
  ⟨univ.val.map z,by simp⟩
def freq (M : Sym (Fin n) l) (j : Fin n) :=
  (M.val.map (fun k => flag (k=j))).sum / (l:ℝ)
theorem empirical (z : Fin l → Fin n) (f : Fin n → ℝ) :
    E (freq (bag z)) f = avg l f z := by
  have e (j : Fin n) :
      freq (bag z) j = (∑ i, flag (z i = j))/(l:ℝ) := by
    unfold freq bag
    rw [Multiset.map_map];rfl
  simp only [E,e,sum_mul,avg,div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  simp [flag]
  rw [← mul_sum,mul_comm]

theorem empiricalDist (hl : 0 < l) (z : Fin l → Fin n) : Dist (freq (bag z)) := by
  constructor
  · intro j
    have eq : freq (bag z) j = (∑ i, flag (z i = j))/(l:ℝ) := by
      unfold freq bag;rw [Multiset.map_map];rfl
    rw [eq]
    exact div_nonneg (sum_nonneg (fun i _ => flag_nn _)) (Nat.cast_nonneg _)
  · have ht := empirical z (fun _ => 1)
    have h : (l:ℝ) ≠ 0 := by positivity
    simpa [E,avg,h] using ht

#print axioms cheb
#print axioms empirical
end
end Edge2
