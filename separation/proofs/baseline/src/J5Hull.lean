import J5Separate
import J5Ghost
import J5Mom

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

theorem avail (hi : 3*t ≤ 2*m) : Nonempty (Slice m t) := by
  let f : Fin t ↪ Fin m := ⟨Fin.castLE (by omega),fun _ _ e => Fin.ext (congrArg (@Fin.val m) e)⟩
  exact ⟨⟨univ.map f,by rw [card_map,card_univ,Fintype.card_fin]⟩⟩

def trial (M m t : ℕ) (hi : 3*t ≤ 2*m) : Law (Sample M m t) :=
  letI := avail hi
  draw M m t

theorem hull (hm : 4 ≤ m) (lo : m ≤ 3*t) (hi : 3*t ≤ 2*m)
    (big : 10^12*m ≤ M) :
    1 - 1/1000 ≤ (trial M m t hi).E (fun A => flag (balanced A)) := by
  have hm0 : 0 < m := by omega
  have hM : 0 < M := by omega
  let := avail hi
  let P := draw M m t
  have choose (A : Sample M m t) : ∃ w : Vec m, (∑ j, w j^2) ≤ 1 ∧
      (balanced A → w = 0) ∧ (¬balanced A → Unit w ∧ ∀ k, X w (A k) < 0) := by
    by_cases h : balanced A
    · exact ⟨0,by simp,fun _ => rfl,fun e => (e h).elim⟩
    obtain ⟨w,u,b⟩ := vector A hm0 hM h
    exact ⟨w,u.norm.le,fun a => (h a).elim,fun _ => ⟨u,b⟩⟩
  choose w norm yes no using choose
  have loss (A : Sample M m t) :
      ((M:ℝ)/48)*(1 - flag (balanced A)) ≤ P.E (fun B => gap w (A,B)) := by
    have b := P.mono (fun B => lePeak
      (fun i => ∑ k, (max (X (w i) (B k)) 0 - max (X (w i) (A k)) 0)) A)
    refine le_trans ?_ b
    by_cases h : balanced A
    · simp [yes A h,X,flag_yes h]
    rw [flag_no h,sub_zero,mul_one]
    obtain ⟨u,neg⟩ := no A h
    simp only [max_eq_right (neg _).le,sub_zero]
    rw [Law.sumE P (fun k B => max (X (w A) (B k)) 0)]
    have each (k : Fin M) : 1/48 ≤ P.E (fun B => max (X (w A) (B k)) 0) := by
      unfold P draw
      rw [Law.fresh _ k]
      simp only [Function.update_self,Law.const]
      exact positive hm0 lo hi u
    refine le_trans ?_ (sum_le_sum (fun k _ => each k))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact le_of_eq (by ring)
  have a := (P.mono loss).trans (symmetrize w norm hm0 big)
  rw [Law.smul,←Law.sub,Law.const] at a
  change 1-1/1000 ≤ P.E (fun A => flag (balanced A))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  linarith [Nat.cast_nonneg (α:=ℝ) M]

#print axioms hull
end
end J5Hull