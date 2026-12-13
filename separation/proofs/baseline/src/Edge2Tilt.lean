import Edge2Potential

/-! Finite change of law for every empirical heavy-set witness. This uses
the fair-row component alone; the marked component obeys the same lower
bound by its own first and fourth moment estimate. -/
namespace Edge2
open Finset
noncomputable section
variable {n d : ℕ} {s π : ℝ}
def tilt (s : ℝ) (S : Finset (Fin n)) (j : Fin n) := if j ∈ S then 1/2+12*s else 1/2
def heavy (d : ℕ) (y : Vec n) := ∑ j, y j = 1 ∧
  ∃ S : Finset (Fin n), S.card ≤ d ∧ 1/3 ≤ ∑ j ∈ S, y j
def excess (s : ℝ) (y : Vec n) (x : Row n) := flag (1/2+3*s < pay y x)
def likelihood (r : Vec n) (x : Row n) := ∏ j, 2 * atom (r j) (x j)
def ordinary (n : ℕ) := bits (fun _ : Fin n => 1/2)

theorem tiltReg (hs : 0 < s) (hs' : s ≤ 1/48) (S : Finset (Fin n)) (j : Fin n) :
    Regular (tilt s S j) := by
  unfold tilt
  split
  · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  · exact halfReg

theorem exceedMean {r : Vec n} (hr : ∀ j, Regular (r j)) {y : Vec n}
    (big : 1/2+3*s < mean r y) : 1/24 ≤ E (bits r) (excess s y) := by
  apply (bothSides hr y).1.trans
  apply (bitsDist fun i => (hr i).valid).mono
  intro x
  by_cases h : mean r y ≤ pay y x
  · rw [flag_yes h,excess,flag_yes (big.trans_le h)]
  · rw [flag_no h];exact flag_nn _

theorem tiltMean {y : Vec n} (hs : 0 < s) (sm : ∑ j, y j = 1)
    {S : Finset (Fin n)} (mass : 1/3 ≤ ∑ j ∈ S, y j) :
    1/2+3*s < mean (tilt s S) y := by
  have e (j : Fin n) : y j * tilt s S j = y j*(1/2)+(if j ∈ S then y j*(12*s) else 0) := by
    unfold tilt;split <;> ring
  unfold mean
  simp only [e,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,sm]
  nlinarith

theorem changeLaw (r : Vec n) (x : Row n) :
    ordinary n x * likelihood r x = bits r x := by
  unfold ordinary likelihood bits product
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases x j <;> simp [atom]
  ring

theorem second (s : ℝ) (S : Finset (Fin n)) :
    E (ordinary n) (fun x => likelihood (tilt s S) x ^ 2) =
      (1+576*s^2)^S.card := by
  let f (j : Fin n) (x : Bool) := (2*atom (tilt s S j) x)^2
  have e (j : Fin n) : E (atom (1/2)) (f j) = if j ∈ S then 1+576*s^2 else 1 := by
    by_cases h : j ∈ S <;> simp [E,f,atom,tilt,h] <;> ring
  have eq : (fun x => likelihood (tilt s S) x ^ 2) = product f := by
    funext x
    unfold likelihood product f
    exact Finset.prod_pow .. |>.symm
  rw [eq,ordinary,bits,productE]
  simp only [e,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

/-- Pointwise Young inequality, linearized at 1/24, gives a weighted
Cauchy--Schwarz bound without divisions by a random quantity. -/
theorem tiltedChance (hs : 0 < s) (hs' : s ≤ 1/48) {y : Vec n} (hy : heavy d y) :
    (1/24)^2 / (1+576*s^2)^d ≤ E (ordinary n) (excess s y) := by
  obtain ⟨sm,S,hd,mass⟩ := hy
  let r := tilt s S
  let L := likelihood r
  let K := (1+576*s^2)^d
  let F := excess s y
  have hK : 0 < K := by unfold K;positivity
  have hD : Dist (ordinary n) := bitsDist fun _ => halfReg.valid
  have lower : 1/24 ≤ E (ordinary n) (fun x => L x * F x) := by
    apply (exceedMean (tiltReg hs hs' S) (tiltMean hs sm mass)).trans_eq
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc,show ordinary n x * L x = _ from changeLaw r x]
  have upper : E (ordinary n) (fun x => L x ^ 2) ≤ K :=
    (second s S).le.trans (pow_le_pow_right₀ (by nlinarith [sq_nonneg s]) hd)
  have e (x : Row n) :
      (2*K*(1/24)) * (L x * F x) ≤ (1/24)^2 * L x ^ 2 + K^2 * F x := by
    have e' : F x = 0 ∨ F x = 1 := by unfold F excess flag; split <;> simp
    rcases e' with e'|e' <;> rw [e'] <;>
      nlinarith only [sq_nonneg ((1/24:ℝ)*L x-K),sq_nonneg (L x)]
  have le := hD.mono e
  rw [E_add,E_scale,E_scale,E_scale] at le
  rw [div_le_iff₀ hK]
  apply le_of_mul_le_mul_left _ hK
  change _ ≤ K * (E (ordinary n) F * K)
  nlinarith only [le,mul_le_mul_of_nonneg_left lower hK.le,upper]

theorem rowChance (hs : 0 < s) (hs' : s ≤ 1/48) {y : Vec n} (hy : heavy d y)
    (hπ : Strict π) :
    (1/24)^2 / (1+576*s^2)^d ≤ E (law (bias s) (prior π)) (excess s y) := by
  have h0 := tiltedChance hs hs' hy
  have h1 : 1/24 ≤ E (bits (fun _ : Fin n => bias s)) (excess s y) := by
    apply exceedMean (fun _ => regBias hs (by linarith))
    unfold mean
    rw [← sum_mul,hy.1]
    unfold bias; linarith
  have aa : (1/24:ℝ)^2 / (1+576*s^2)^d ≤ 1/24 := by
    exact (div_le_self (by norm_num) (one_le_pow₀ (by nlinarith [sq_nonneg s]))).trans
      (by norm_num)
  rw [lawE]
  have e (p : ℝ) : full p (prior (n:=n) π) = fun _ => p := by funext;simp [full,prior]
  rw [e,e]
  change _ ≤ (1-π)*E (ordinary n) (excess s y) +
    π*E (bits (fun _ : Fin n => bias s)) (excess s y)
  nlinarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hπ.2.le),
    mul_le_mul_of_nonneg_left (aa.trans h1) hπ.1.le]

#print axioms tiltedChance
#print axioms rowChance
end
end Edge2
