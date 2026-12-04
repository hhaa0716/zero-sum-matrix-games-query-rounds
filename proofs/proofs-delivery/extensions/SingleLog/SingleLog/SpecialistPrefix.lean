import SingleLog.PrefixLogWeight

/-! Telescope one specialist's actual weight across successive blocks of
microsteps, in units of the average gain per block. -/
namespace Paper01.SingleLog.SpecialistPrefix
open Finset
open scoped BigOperators

theorem bound {K T : ℕ} {η B : ℝ} (hK : 0 < K) (hη : 0 < η ∧ η ≤ 1/2)
    (w : ℕ → ℕ → ℝ) (block : ℕ → ℝ) (g : ℕ → Fin K → ℝ)
    (initial : w 0 0 = 1) (carry : ∀ a, w a K = w (a+1) 0)
    (hg : ∀ a j, |g a j| ≤ 1)
    (update : ∀ a (j : Fin K), w a (j.val+1) = w a j * (1+η*g a j))
    (average : ∀ a, ∑ j, g a j = (K:ℝ) * block a)
    (cap : ∀ a ≤ T, w a 0 ≤ B) (k : ℕ) (hk : k ≤ T) :
    (∑ a ∈ range k, block a) ≤ Real.log B/(η*K) + η*T := by
  let v (a j : ℕ) := if h : j < K then g a ⟨j,h⟩ else 0
  have stage (a : ℕ) (hp : 0 < w a 0) :
      0 < w (a+1) 0 ∧
      η * ((K:ℝ) * block a) ≤ Real.log (w (a+1) 0) - Real.log (w a 0) + (K:ℝ)*η^2 := by
    have h := PrefixLogWeight.prefix_bound hη (w a) (v a) K hp
      (fun j hj => by simpa only [v, dif_pos hj] using hg a ⟨j,hj⟩)
      (fun j hj => by simpa only [v, dif_pos hj] using update a ⟨j,hj⟩)
    have sum_eq : ∑ j ∈ range K, v a j = (K:ℝ) * block a := by
      rw [← Fin.sum_univ_eq_sum_range, ← average]
      exact sum_congr rfl fun j _ => dif_pos j.isLt
    rwa [sum_eq, carry] at h
  have all_blocks (p : ℕ) :
      0 < w p 0 ∧ (η*K) * (∑ a ∈ range p, block a) ≤
        Real.log (w p 0) + (p:ℝ)*K*η^2 := by
    induction p with
    | zero => simp [initial]
    | succ p ih =>
      obtain ⟨hp, hs⟩ := stage p ih.1
      refine ⟨hp, ?_⟩
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih.2, hs]
  have h := all_blocks k
  have top := Real.log_le_log h.1 (cap k hk)
  have nterm := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ T by exact_mod_cast hk)
    (show 0 ≤ (K:ℝ)*η^2 by positivity)
  have denom : 0 < η*(K:ℝ) := mul_pos hη.1 (by exact_mod_cast hK)
  apply (mul_le_mul_iff_right₀ denom).mp
  have cancel : (η*(K:ℝ)) * (Real.log B/(η*K)) = Real.log B := by
    rw [mul_comm, div_mul_cancel₀ _ denom.ne']
  rw [mul_add, cancel]
  linarith only [h.2, top, nterm]

#print axioms bound
end Paper01.SingleLog.SpecialistPrefix
