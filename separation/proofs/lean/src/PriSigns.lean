import V2Distribution
namespace Pri
open Matched Finset
noncomputable section

theorem normalize {ι : Type} [Fintype ι] (b w : ι → ℝ) (L : ℕ)
    (hm : ∀ k ≤ L, ∑ i, w i * b i ^ k = (0:ℝ)^k) (s θ : ℝ) (ht : θ ≤ 1 / (∑ i, |w i|)) :
    ∃ p q : Law (Option ι), p.wt none = 0 ∧ θ ≤ q.wt none ∧
      (∀ i, p.wt (some i) ≤ |w i|) ∧ (∀ i, q.wt (some i) ≤ |w i|) ∧ ∀ k ≤ L,
      p.E (fun i => (i.elim 0 (fun j => s * b j)) ^ k) =
      q.E (fun i => (i.elim 0 (fun j => s * b j)) ^ k) := by
  let a : Option ι → ℝ := fun i => i.elim 0 (fun j => s*b j)
  let u : Option ι → ℝ := fun i => i.elim 0 (fun j => max (w j) 0)
  let z : Option ι → ℝ := fun i => i.elim 1 (fun j => max (-w j) 0)
  have hu (i) : 0 ≤ u i := by cases i <;> simp [u]
  have hz (i) : 0 ≤ z i := by cases i <;> simp [z]
  have diff (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)];ring
    · rw [max_eq_left h,max_eq_right (by linarith)];ring
  have he (k : ℕ) (hk : k ≤ L) :
      ∑ i, u i * (a i)^k = ∑ i, z i * (a i)^k := by
    have m : (∑ i, w i * (s*b i)^k) = (0:ℝ)^k := by
      calc
        _ = s^k * ∑ i, w i * b i^k := by rw [mul_sum];apply sum_congr rfl; intros;rw [mul_pow];ring
        _ = _ := by rw [hm k hk,← mul_pow,mul_zero]
    rw [← sub_eq_zero,← sum_sub_distrib,Fintype.sum_option]
    simp only [u,z,a,Option.elim_none,Option.elim_some,zero_mul,one_mul,← sub_mul,diff,m]
    ring
  let M := ∑ i, u i
  have me : M = ∑ i, z i := by simpa [M] using he 0 (Nat.zero_le _)
  have m1 : 1 ≤ M := by
    rw [me,Fintype.sum_option]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hz _)
  have mp : 0 < M := zero_lt_one.trans_le m1
  have cap : M ≤ ∑ i, |w i| := by
    unfold M
    rw [Fintype.sum_option]
    change 0 + (∑ i, max (w i) 0) ≤ _
    rw [zero_add]
    exact sum_le_sum (fun i _ => max_le (le_abs_self _) (abs_nonneg _))
  have su : ∑ i, u i/M = 1 := by rw [← sum_div];exact div_self mp.ne'
  have sz : ∑ i, z i/M = 1 := by rw [← sum_div,← me];exact div_self mp.ne'
  refine ⟨⟨fun i => u i/M,fun i => div_nonneg (hu i) mp.le,su⟩,
    ⟨fun i => z i/M,fun i => div_nonneg (hz i) mp.le,sz⟩,zero_div M,
    ht.trans (one_div_le_one_div_of_le mp cap),?_,?_,?_⟩
  · intro i
    exact (div_le_self (hu (some i)) m1).trans (max_le (le_abs_self _) (abs_nonneg _))
  · intro i
    exact (div_le_self (hz (some i)) m1).trans (max_le (neg_le_abs _) (abs_nonneg _))
  · intro k hk
    change ∑ i, u i / M * (a i)^k = ∑ i, z i / M * (a i)^k
    simp only [div_mul_eq_mul_div, ← sum_div, he k hk]

#print axioms normalize
end
end Pri
