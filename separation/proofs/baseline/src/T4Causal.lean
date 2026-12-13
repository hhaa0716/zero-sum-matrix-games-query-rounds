import T4Tape
import GridFirst

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
variable {N : ℕ} [NeZero N]
abbrev Raw (n : ℕ) := Cell n → ℚ
def read (A : Raw n) (i j : Fin n) : ℝ := A (i,j)
def cells (a : Pair n) : List (Cell n) :=
  [(a.1.1,a.2.1),(a.1.2,a.2.1),(a.1.1,a.2.2)]
def requests (η : ℝ) : ∀ t : ℕ, Tape N t → Run n → Raw n → ℕ → List (Cell n)
  | 0, _, _, _, _ => []
  | _+1, w, s, _, 0 => cells (draw N s (Prod.fst w))
  | t+1, w, s, A, j+1 => requests η t (Prod.snd w)
    (advance (read A) η s (draw N s (Prod.fst w))) A j

theorem len (η : ℝ) (t : ℕ) (w : Tape N t) (s : Run n) (A : Raw n) (j : ℕ) (h : j<t) :
    (requests η t w s A j).length = 3 := by
  induction t generalizing j s with
  | zero => omega
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Prod.snd w) (advance (read A) η s (draw N s (Prod.fst w))) j (by omega)

theorem readsAgree (η : ℝ) (s : Run n) (a : Pair n) (A B : Raw n)
    (h : ∀ p ∈ cells a, A p=B p) :
    advance (read A) η s a = advance (read B) η s a := by
  unfold advance read
  rw [h (a.1.2,a.2.1) (by simp [cells]),h (a.1.1,a.2.2) (by simp [cells]),
    h (a.1.1,a.2.1) (by simp [cells])]

theorem causal (η : ℝ) (t : ℕ) (w : Tape N t) (s : Run n) :
    Causal (fun _ => True) (requests η t w s) (fun A => play (read A) η t w s) t := by
  induction t generalizing s with
  | zero =>
    constructor
    · intro _ _ _ _ j hj;omega
    · intros;rfl
  | succ t ih =>
    let a := draw N s (Prod.fst w)
    let v := Prod.snd w
    have go (A B : Raw n) (j : ℕ) (u : agree (requests η (t+1) w s) A B (j+1)) :
        advance (read A) η s a = advance (read B) η s a ∧
        agree (requests η t v (advance (read A) η s a)) A B j := by
      refine ⟨readsAgree η s a A B (u 0 (by omega)),?_⟩
      intro i hi p hp
      exact u (i+1) (by omega) p hp
    constructor
    · intro A B _ _ j hj h
      cases j with
      | zero => rfl
      | succ i =>
        obtain ⟨eq,g⟩ := go A B i h
        change requests η t v (advance (read A) η s a) A i =
          requests η t v (advance (read B) η s a) B i
        rw [← eq]
        exact (ih v _).next A B trivial trivial i (by omega) g
    · intro A B _ _ h
      obtain ⟨eq,g⟩ := go A B t h
      change play (read A) η t v (advance (read A) η s a) =
        play (read B) η t v (advance (read B) η s a)
      rw [← eq]
      exact (ih v _).final A B trivial trivial g

theorem realizes (η : ℝ) (t : ℕ) (w : Tape N t) (s : Run n) :
    ∃ (ask : Rule (Cell n) ℚ) (out : Transcript (Cell n) ℚ → ℝ),
    ∀ A : Raw n, let h := run ask (fun _ => A) t
                 out h = play (read A) η t w s ∧ (addresses h).card = queryCount h ∧
                  queryCount h ≤ min (n*n) (3*t) := by
  let p := requests η t w s
  let res := fun A => play (read A) η t w s
  have c := causal η t w s
  have cc := cached_causal c
  refine ⟨queryRule (fun _ => True) (cached p),readOutput 0 (fun _ => True) (cached p) res t,?_⟩
  intro A
  refine ⟨compiled_output cc A trivial 0, Unified.distinct c A trivial,?_⟩
  dsimp only [p]
  rw [compiled_cost cc A trivial]
  apply le_min
  · rw [cached_count]
    exact (card_le_univ _).trans (by simp [Cell])
  · apply le_trans (sum_le_sum (s:=range t) (fun j _ => cached_batch_le _ A j))
    exact le_of_eq (by rw [sum_congr rfl (fun j hj => len η t w s A j (mem_range.mp hj))]
                       simp [Nat.mul_comm])

#print axioms len
#print axioms causal
#print axioms realizes
end
end Bandit

