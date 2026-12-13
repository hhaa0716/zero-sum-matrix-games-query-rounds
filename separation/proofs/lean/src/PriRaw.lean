import PriDefs
open Matched Finset Real

namespace Pri
noncomputable section
variable {ι : Type} [Fintype ι]
def off (b : ℝ) : ℝ := if 16 < |b| then |b|^12 else 0

/-- Signed extrapolation at zero. The inner nodes have negative sign. -/
structure Raw (ι : Type) [Fintype ι] (L : ℕ) (s r D : ℝ) where
  b : ι → ℝ
  w : ι → ℝ
  bound : ∀ i, s * |b i| ≤ r/2
  safe : ∀ i, b i ≤ -8 ∨ 16 < |b i|
  matched : ∀ k ≤ L, ∑ i, w i * b i ^ k = (0:ℝ)^k
  cap : ∑ i, |w i| ≤ exp (D/10)
  tail : ∑ i, |w i| * off (b i) ≤ exp (-6*D)

theorem off_nonneg (t : ℝ) : 0 ≤ off t := by unfold off;split <;> positivity

theorem point {b s : ℝ} (hs : 0 < s) (k : ℕ) (hk : k ≤ 12) :
    (if 16*s < |s*b| then (s*b)^k else 0) ≤ s^k * off b := by
  by_cases h : 16*s < |s*b|
  · have a : 16 < |b| := by
      rw [abs_mul,abs_of_pos hs,mul_comm] at h
      exact lt_of_mul_lt_mul_left h hs.le
    rw [if_pos h,mul_pow,off,if_pos a]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_abs_self _).trans ((abs_pow b k).le.trans (pow_le_pow_right₀ (by linarith) hk))
  · rw [if_neg h]
    exact mul_nonneg (by positivity) (off_nonneg _)

theorem loss {b s : ℝ} (hs : 0 < s) (h : b ≤ -8 ∨ 16 < |b|) :
    (max (s*b + 8*s) 0)^2 ≤ 4*s^2 * off b := by
  rcases h with h|h
  · have g : s*b + 8*s ≤ 0 := by nlinarith
    rw [max_eq_right g,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (off_nonneg _)
  · have m : max (s*b + 8*s) 0 ≤ 2*s*|b| :=
      max_le (by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) hs.le]) (by positivity)
    refine (pow_le_pow_left₀ (le_max_right _ _) m 2).trans ?_
    rw [mul_pow,mul_pow,off,if_pos h]
    norm_num
    have e := pow_le_pow_right₀ (show 1 ≤ |b| by linarith) (by decide : 2 ≤ 12)
    rw [sq_abs] at e
    exact mul_le_mul_of_nonneg_left e (by positivity)

variable {L : ℕ} {s r D x θ : ℝ}
def scaled (a : ι → ℝ) (s : ℝ) (i : Option ι) := i.elim 0 (fun j => s * a j)

theorem truncate (R : Raw ι L s r D) {p : Law (Option ι)}
    (hw : ∀ i, p.wt (some i) ≤ |R.w i|) {c : ℝ} (hc : 0 ≤ c)
    (f : Option ι → ℝ) (hn : p.wt none * f none = 0)
    (hi : ∀ i, f (some i) ≤ c * off (R.b i)) :
    p.E f ≤ c * exp (-6*D) := by
  rw [Law.E,Fintype.sum_option,hn,zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left R.tail hc)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ p.wt (some i) * (c * off (R.b i)) :=
      mul_le_mul_of_nonneg_left (hi i) (p.nn _)
    _ ≤ |R.w i| * (c * off (R.b i)) :=
      mul_le_mul_of_nonneg_right (hw i) (mul_nonneg hc (off_nonneg _))
    _ = _ := by ring

theorem raw_law (R : Raw ι L s r D) (hs : 0 < s) (hx : 0 < x)
    (hD : D = log (2+x)) (hbig : 10^6 ≤ D) (hr : 0 < r)
    (p q : Law (Option ι)) (hp : p.wt none = 0) (hq : θ ≤ q.wt none)
    (hu : ∀ i, p.wt (some i) ≤ |R.w i|) (hv : ∀ i, q.wt (some i) ≤ |R.w i|)
    (hm : ∀ k ≤ L, p.E (fun i => (i.elim 0 (fun j => s*R.b j)) ^ k) =
         q.E (fun i => (i.elim 0 (fun j => s*R.b j)) ^ k)) :
    Nonempty (Center.Prior (Option ι) L s r θ x) := by
  let y := scaled R.b s
  have expx : exp (-6*D) ≤ 1/x^4 := by
    have hxl : log x ≤ D := hD ▸ log_le_log hx (by linarith)
    rw [one_div,← exp_log (by positivity : 0 < x^4),← exp_neg,log_pow]
    apply exp_le_exp.mpr
    norm_num
    linarith
  have tk (v : Law (Option ι)) (h : v=p ∨ v=q) {k : ℕ} (hk : k ≤ 12) :
      v.E (fun i => if 16*s < |y i| then y i^k else 0) ≤ s^k * exp (-6*D) := by
    have hw : ∀ i, v.wt (some i) ≤ |R.w i| := h.elim (by rintro rfl;exact hu) (by rintro rfl;exact hv)
    apply truncate R hw (by positivity)
    · simp [y,scaled,not_lt_of_ge (show 0 ≤ 16*s by positivity)]
    · intro i; exact point hs k hk
  have t (v : Law (Option ι)) (h : v=p ∨ v=q) {k : ℕ} (hk : k ≤ 12) :
      v.E (fun i => if 16*s < |y i| then y i^k else 0) ≤ s^k/x^4 := by
    refine (tk v h hk).trans ?_
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left expx (pow_nonneg hs.le k)
  refine ⟨⟨y,p,q,?_,hm,?_,?_,?_,fun v h => t v h (by decide),fun v h => t v h (by decide)⟩⟩
  · rintro (_|i)
    · simp [y,scaled]; positivity
    · simpa [y,scaled,abs_mul,abs_of_pos hs] using R.bound i
  · rw [Law.E,Fintype.sum_option]
    have he : flag (y none = 0) = 1 := by simp [y,scaled,flag]
    rw [he,mul_one]
    exact hq.trans (le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (q.nn _) (by unfold flag;split <;> norm_num)))
  · refine le_trans (truncate R hu (by positivity : 0 ≤ 4*s^2)
      (fun i => (max (y i + 8*s) 0)^2) (by simp [hp]) (fun i => loss hs (R.safe i))) ?_
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left expx (by positivity : 0 ≤ 4*s^2)
  · intro v h
    have e (i : Option ι) : y i ^ 2 ≤ (16*s)^2 + (if 16*s < |y i| then y i ^ 2 else 0) := by
      split
      · exact le_add_of_nonneg_left (by positivity)
      · rename_i he
        rw [add_zero,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt he) 2
    have z := v.mono e
    rw [Law.add,Law.const] at z
    have w := (tk v h (by decide : 2 ≤ 12)).trans
      (mul_le_of_le_one_right (sq_nonneg s) (exp_le_one_iff.mpr (by linarith)))
    nlinarith
end
end Pri
