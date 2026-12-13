import V2Tail
namespace Matched
open Finset Real
open scoped Classical
noncomputable section
variable {n : ℕ} {s : ℝ}

theorem line (u : Row n) (a : Marks n) (e : Fin n → Cell n) (he : Function.Injective e)
    (f : Fin n → Bool → ℝ) :
    (bits u a).E (fun A => exp (∑ j, f j (A (e j)))) =
      ∏ j, (coin (probBit u a (e j))).E (fun b => exp (f j b)) := by
  let g (c : Cell n) (b : Bool) := ∏ j, if c = e j then exp (f j b) else 1
  have eq (A : Board n) : exp (∑ j, f j (A (e j))) = ∏ c, g c (A c) := by
    unfold g
    rw [Real.exp_sum,prod_comm]
    simp
  simp only [eq]
  unfold bits
  rw [Law.independent _ g]
  symm
  apply Fintype.prod_of_injective e he
  · intro c hc
    have h : ∀ j, c ≠ e j := fun j eq => hc ⟨j,eq.symm⟩
    simp [g,h]
  · intro j
    simp [g,he.eq_iff]

/-- The empty support is already charged by the non-strict bad event. -/
theorem threshold (u : Row n) (a : Marks n) (e : Fin n → Cell n) (he : Function.Injective e)
    (P : Fin n → Prop) [DecidablePred P] (f : Bool → ℝ) (hs : 0 < s)
    (bound : ∀ j, P j → (coin (probBit u a (e j))).E (fun b => exp (s/4*f b))
      ≤ exp (-(s^2/8))) :
    (bits u a).E (fun A => flag (0 ≤ ∑ j, if P j then f (A (e j)) else 0)) ≤
      ∏ j, tilt s (P j) := by
  let g (j : Fin n) (b : Bool) := s/4*(if P j then f b else 0)
  refine le_trans ?_ ((line u a e he g).le.trans ?_)
  · apply Law.mono
    intro A
    unfold g
    rw [← mul_sum]
    unfold flag
    split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by assumption))
    · exact (exp_pos _).le
  · apply prod_le_prod
    · intro j _
      apply sum_nonneg
      intro b _
      exact mul_nonneg ((coin _).nn _) (exp_pos _).le
    · intro j _
      by_cases h : P j
      · simpa only [g,tilt,if_pos h] using bound j h
      · simp [g,tilt,h]

def weakBad (s : ℝ) (a : Marks n) (i : Fin n) (A : Board n) :=
  0 ≤ ∑ j, if a j then val (A (i,j))-(1/2-3*s) else 0

def strongBad {L : ℕ} (s : ℝ) (z : Fin n → Idx L) (j : Fin n) (A : Board n) :=
  0 ≤ ∑ i, if z i = none then (1/2-s)-val (A (i,j)) else 0

theorem weakLine {u : Row n} (a : Marks n) (i : Fin n) (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : -1 ≤ u i) (hu' : u i ≤ -8*s) :
    (bits u a).E (fun A => flag (weakBad s a i A)) ≤ ∏ j, tilt s (a j) := by
  refine threshold u a (fun j => (i,j)) (fun _ _ e => (Prod.mk.inj e).2)
    (fun j => a j) (fun b => val b-(1/2-3*s)) hs ?_
  intro j hj
  simp only [probBit,if_pos hj]
  exact upperBit (p:=(1+u i)/2) (d:=1/2-3*s) (by linarith) (by linarith) hs hs1 (by linarith) (by linarith)

theorem strongLine {L : ℕ} {B ε : ℝ} (P : Pair L s B ε) (z : Fin n → Idx L)
    (a : Marks n) (j : Fin n) (hs : 0 < s) (hs1 : s ≤ 1/2) :
    (bits (P.b ∘ z) a).E (fun A => flag (strongBad s z j A)) ≤
      ∏ i, tilt s (z i = none) := by
  refine threshold (P.b ∘ z) a (fun i => (i,j)) (fun _ _ e => (Prod.mk.inj e).1)
    (fun i => z i = none) (fun b => (1/2-s)-val b) hs ?_
  intro i hi
  simp only [probBit,Function.comp_apply,hi,P.zero,ite_self,add_zero]
  exact lowerBit (d:=1/2-s) hs (by linarith) (by linarith) (by linarith)

#print axioms threshold
#print axioms weakLine
#print axioms strongLine
end
end Matched

