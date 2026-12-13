import J5Orient

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

open scoped Classical

theorem left (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r) (i j : Fin n) (b : Bool) :
    (coin (probBit θ u a (i,j))).wt b =
      Edge2.atom (1-probBit θ u a (i,j)) (flip b) := by
  obtain ⟨h,l⟩ := H.prob a (c:=(i,j)) (hu i)
  change _ = Edge2.atom _ (!b)
  cases b <;> simp [coin,Edge2.atom,min_eq_right l,max_eq_right h]

theorem right (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r) (i j : Fin n) (b : Bool) :
    (coin (probBit θ u a (i,j))).wt b =
      Edge2.atom (probBit θ u a (i,j)) b := by
  obtain ⟨h,l⟩ := H.prob a (c:=(i,j)) (hu i)
  cases b <;> simp [coin,Edge2.atom,min_eq_right l,max_eq_right h]

variable {l L : ℕ} {s B ε : ℝ} [NeZero n]

theorem weakFixed (H : Scale θ r) (u : Row n) (a : Marks n)
    (hu : ∀ i, |u i| ≤ r) (low : ∀ i, u i ≤ -8*s)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (bits θ u a).E (fun A => flag (1/2-3*s < value A)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (a i) := by
  refine net (Equiv.prodComm _ _) flip _ (fun i j => 1-probBit θ u a (j,i))
    (fun i j b => left H u a hu j i b) (fun i => a i) ?_ ?_ hl hs hscale _ weak
  · intro i j
    obtain ⟨lo,hi⟩ := H.prob a (c:=(j,i)) (hu j)
    constructor <;> linarith
  · intro i h j
    simp only [probBit,h,if_true]
    refine ⟨Or.inr (Or.inr ?_),?_⟩
    · constructor <;> linarith [low j,(abs_le.mp (hu j)).1,H.short]
    · linarith [low j]

theorem strongFixed (H : Scale θ r) (P : Pair L s B ε) (z : Fin n → Idx L) (a : Marks n)
    (hu : ∀ i, |(P.b ∘ z) i| ≤ r)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (bits θ (P.b ∘ z) a).E (fun A => flag (value A < 1/2-s)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (z i = none) := by
  refine net (Equiv.refl _) (Equiv.refl _) _ (fun i j => probBit θ (P.b ∘ z) a (i,j))
    (right H _ a hu) (fun i => z i = none) ?_ ?_ hl hs hscale _ strong
  · intro i j
    exact H.prob a (c:=(i,j)) (hu i)
  · intro i h j
    simp only [probBit,Function.comp_apply,h,P.zero,mul_zero,ite_self]
    norm_num [Edge2.Regular]

theorem weakProb (H : Scale θ r) (P : Pair L s B ε) (radius : r = 2*B*s)
    (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (lawOnBoards n P P.weak θ).E (fun A => flag (1/2-3*s < value A)) ≤
      ((n+l-1).choose l:ℝ) * exp (-(n*θ*(1/4)^2/16)) := by
  rw [onBoards,experiment]
  let p := Law.joint (fun _ : Fin n => P.weak)
  apply le_trans _ (p.const _).le
  apply Law.mono_on
  intro z hz
  have low (i : Fin n) : (P.b ∘ z) i ≤ -8*s := by
    have ne := supported P hz i
    change P.b (z i) ≤ _
    cases h : z i with
    | none => contradiction
    | some a => exact P.hi a
  have hmark : θ ≤ (coin θ).E (fun b => flag (b = true)) := by
    rw [coin_e H.pos.le (by linarith [H.small])];simp [flag]
  have hu (i : Fin n) : |(P.b ∘ z) i| ≤ r :=
    (P.bound hs radius (z i)).trans (by linarith [H.radius])
  unfold pay
  refine ((marks n θ).mono (fun a => weakFixed H _ a hu low hl hs hscale)).trans ?_
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left
    (random_support (coin θ) (fun b => b = true) (by norm_num) (by norm_num) hmark)
    (Nat.cast_nonneg _)

theorem strongProb (H : Scale θ r) (P : Pair L s B ε) (radius : r = 2*B*s)
    (he : θ ≤ ε) (hl : 0 < l) (hs : 0 < s) (hscale : 96 ≤ (l:ℝ)*s^2) :
    (lawOnBoards n P P.strong θ).E (fun A => flag (value A < 1/2-s)) ≤
      ((n+l-1).choose l:ℝ) * exp (-(n*θ*(1/4)^2/16)) := by
  rw [onBoards,experiment]
  let p := Law.joint (fun _ : Fin n => P.strong)
  have hmark : θ ≤ P.strong.E (fun j => flag (j = none)) := by
    simpa [Law.E,Pair.strong,flag] using he.trans P.heavy
  have hp (z : Fin n → Idx L) :
      pay θ (P.b ∘ z) (fun A => flag (value A < 1/2-s)) ≤
      ((n+l-1).choose l:ℝ) * ∏ i, tilt (1/4) (z i = none) :=
    ((marks n θ).mono (fun a => strongFixed H P z a (fun i =>
      (P.bound hs radius (z i)).trans (by linarith [H.radius])) hl hs hscale)).trans
        ((marks n θ).const _).le
  refine (p.mono hp).trans ?_
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left (random_support P.strong (fun j => j = none) (by norm_num)
    (by norm_num) hmark) (Nat.cast_nonneg _)

#print axioms weakProb
#print axioms strongProb
end
end Matched.Center