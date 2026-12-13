import Edge2Base

/-! Fourth moment for weighted independent bits, including observed coordinates
with deterministic rates. -/
namespace Edge2
open Finset
noncomputable section
variable {n : ℕ}

def Regular (r : ℝ) := r = 0 ∨ r = 1 ∨ (1/2 ≤ r ∧ r ≤ 3/4)
theorem Regular.valid {r : ℝ} (hr : Regular r) : Valid r := by
  rcases hr with rfl|rfl|⟨a,b⟩ <;> constructor <;> linarith

def zbit (r c : ℝ) (x : Bool) := c * (bit x-r)
theorem zzero (r c : ℝ) : E (atom r) (zbit r c) = 0 := by
  simp [E,zbit,bit,atom]
  ring
theorem zfour {r : ℝ} (hr : Regular r) (c : ℝ) :
    E (atom r) (fun x => zbit r c x ^ 4) ≤
      6 * E (atom r) (fun x => zbit r c x ^ 2) ^ 2 := by
  have h : 0 ≤ r*(1-r)*(9*r*(1-r)-1) := by
    rcases hr with rfl|rfl|⟨a,b⟩
    · norm_num
    · norm_num
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  simp [E,zbit,bit,atom]
  nlinarith only [mul_nonneg h (show 0 ≤ c^4 by positivity)]

def Z (r y : Vec n) (S : Finset (Fin n)) (x : Row n) :=
  ∑ i ∈ S, zbit (r i) (y i) (x i)
theorem Zind (r y : Vec n) {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) (k : ℕ) :
    independentOf j (fun x => Z r y S x ^ k) := by
  intro x
  have h : Z r y S (toggle j x) = Z r y S x := by
    apply sum_congr rfl
    intro i hi
    have ne : i ≠ j := by rintro rfl; exact hj hi
    rw [toggle,Function.update_of_ne ne]
  exact congrArg (· ^ k) h

theorem Zadd (r y : Vec n) {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    Z r y (insert j S) = fun x => zbit (r j) (y j) (x j) + Z r y S x := by
  funext x; exact sum_insert hj

theorem oneBit (r : Vec n) (hr : ∀ i, Regular (r i)) (j : Fin n) (f : Bool → ℝ) :
    E (bits r) (fun x => f (x j)) = E (atom (r j)) f := by
  have h := independent r j f (g:=fun _ => 1) (fun _ => rfl)
  simpa only [mul_one,(bitsDist (fun i => (hr i).valid)).const] using h

theorem moments (r y : Vec n) (hr : ∀ i, Regular (r i)) (S : Finset (Fin n)) :
    E (bits r) (Z r y S) = 0 ∧
    E (bits r) (fun x => Z r y S x ^ 4) ≤
      6 * (E (bits r) (fun x => Z r y S x ^ 2))^2 := by
  induction S using Finset.induction_on with
  | empty => simp [E,Z]
  | @insert j S hj ih =>
    let f := zbit (r j) (y j)
    let g := Z r y S
    let P := bits r
    let A := atom (r j)
    have e (k : ℕ) : E P (fun x => f (x j) ^ k) = E A (fun b => f b ^ k) :=
      oneBit r hr j (fun b => f b ^ k)
    have eq (k l : ℕ) : E P (fun x => f (x j)^k * g x^l) =
        E A (fun b => f b ^ k) * E P (fun x => g x ^ l) :=
      independent r j (fun b => f b ^ k) (Zind r y hj l)
    have ez : E A f = 0 := zzero _ _
    have gz : E P g = 0 := ih.1
    have a2 : E P (fun x => (f (x j)+g x)^2) = E A (fun b => f b ^ 2) +
        E P (fun x => g x ^ 2) := by
      have decomp (x : Row n) : (f (x j)+g x)^2 =
          f (x j)^2 + 2*(f (x j)^1*g x^1) + g x^2 := by ring
      simp only [decomp,E_add,E_scale,e,eq]
      simp only [pow_one,ez,zero_mul,mul_zero,add_zero]
    have a4 : E P (fun x => (f (x j)+g x)^4) = E A (fun b => f b ^ 4) +
        6*(E A (fun b => f b ^ 2) * E P (fun x => g x ^ 2)) +
        E P (fun x => g x ^ 4) := by
      have decomp (x : Row n) : (f (x j)+g x)^4 =
          f (x j)^4 + 4*(f (x j)^3*g x^1) + 6*(f (x j)^2*g x^2) +
          4*(f (x j)^1*g x^3) + g x^4 := by ring
      simp only [decomp,E_add,E_scale,e,eq]
      simp only [pow_one,ez,gz,zero_mul,mul_zero,add_zero]
    rw [Zadd _ _ hj]
    constructor
    · rw [E_add,oneBit r hr j (zbit (r j) (y j)),zzero,ih.1,add_zero]
    · change E P (fun x => (f (x j)+g x)^4) ≤ 6 * (E P (fun x => (f (x j)+g x)^2))^2
      rw [a4,a2]
      have ha : 0 ≤ E A (fun b => f b ^ 2) := (atomDist (hr j).valid).nn (fun _ => sq_nonneg _)
      have hb : 0 ≤ E P (fun x => g x ^ 2) := (bitsDist (fun i => (hr i).valid)).nn
        (fun _ => sq_nonneg _)
      have hf : E A (fun b => f b ^ 4) ≤ 6 * E A (fun b => f b ^ 2) ^ 2 :=
        zfour (hr j) (y j)
      have hg : E P (fun x => g x ^ 4) ≤ 6 * E P (fun x => g x ^ 2) ^ 2 := ih.2
      nlinarith only [hf,hg,mul_nonneg ha hb]

#print axioms moments
end
end Edge2
