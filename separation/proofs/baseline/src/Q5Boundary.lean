import Q5Resolve

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

variable (s : Tuning T)
abbrev Refine (v : Slot t a) (c : ℕ) := {u : Slot t c // v.kept=true → u.kept=true}

theorem resolve (hJ : 0<J) (hK : 0<K) (ht : t≤T) (D : ℕ)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (u : Pause t a)
    (S : Grid n J → Prop) (w : Grid n J → ℝ) (ww : ∀ b,0≤w b) (z : ℝ)
    (pay : ∀ b,S b → ∀ j<t,center (board b) (F j) = Z j)
    (pos : ∀ b,S b → 0≤z)
    (rare : 12*shrink s.b ≤ s.d) (steps : RoundBudget.star s.L+1 < RoundBudget.star s.b + k) :
    On S k s.c (fun b => billed s D (board b) F i (.wait u) (w b) z + s.P*shrink s.L)
      (fun b (y : Refine (.wait u) ℓ) => billed s D (board b) F i y.val (w b) z) := by
  have test := reviewRange (by norm_num : (0:ℝ)≤6) s.cp.le s.bp s.cap hJ hK i
    u.born F Z S (fun b h j hj => pay b h j (hj.trans_le u.made)) w s.pp.le ww steps
  apply test.convert (fun ok => ⟨.ready (resolved t ok),
    fun h => False.elim (Bool.false_ne_true h)⟩)
  exact fun b h y => charge_long s ht _ _ _ u y (pos b h) (ww b) rare D

theorem advance_mod (hd : 0<D) (ne : (t+1)%D≠0) : (t+1)%D=t%D+1 := by
  have le := Nat.mod_lt t hd
  have eq : (t+1)%D=(t%D+1)%D := by simp
  rw [eq] at ne ⊢
  have stop : t%D+1<D := by
    by_contra! h
    have yes : t%D+1=D := by omega
    exact ne (by simp [yes])
  exact Nat.mod_eq_of_lt stop

theorem boundary (hJ : 0<J) (hK : 0<K) (ht : t<T) (hd : 0<D)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (v : Slot (t+1) (t%D+1))
    (S : Grid n J → Prop) (w : Grid n J → ℝ) (ww : ∀ b,0≤w b) (z : ℝ)
    (pay : ∀ b,S b → ∀ j≤t,center (board b) (F j) = Z j)
    (pos : ∀ b,S b → 0≤z)
    (rare : 12*shrink s.b ≤ s.d) (steps : RoundBudget.star s.L+1 < RoundBudget.star s.b + k) :
    On S (if (t+1)%D=0 then k else 0) s.c
      (fun b => billed s D (board b) F i v (w b) z + s.P*shrink s.L)
      (fun b (y : Refine v ((t+1)%D)) => billed s D (board b) F i y.val (w b) z) := by
  have p := mul_nonneg s.pp.le (shrink_pos s.L).le
  by_cases sync : (t+1)%D=0
  · rw [if_pos sync]
    cases v with
    | ready u =>
      apply On.pure ⟨.ready u,id⟩
      exact fun _ _ => le_add_of_nonneg_right p
    | wait u =>
      exact resolve s hJ hK ht D F Z i u S w ww z
        (fun b h j hj => pay b h j (Nat.le_of_lt_succ hj)) pos rare steps
  rw [if_neg sync,advance_mod hd sync]
  apply On.pure ⟨v,id⟩
  exact fun _ _ => le_add_of_nonneg_right p

#print axioms boundary
end Timed
end
end Review

