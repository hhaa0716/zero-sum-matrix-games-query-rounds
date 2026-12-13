import Q5On
import Q5Meter

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {N : ℕ} {H : ℝ}

/-- Prefix certificate for the seed, inherited independently of admissions. -/
structure Seen (T K : ℕ) (t : ℕ) (H : ℝ) (A : Board n) (u : Team n)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (W : Weights n) : Prop where
  valid : Cover T K H A u
  weight : Healthy W
  pay : ∀ j<t,center A (F j) = Z j
  tail : ∀ i∈u, ∀ r≤t, tally A F i r t ≤ token T K t W i
  interval : ∀ i∈u, ∀ r j, r≤j → j≤t → tally A F i r j ≤ 1/8

variable {A : Board n} {u : Team n} {F : ℕ → Path n K} {Z : ℕ → ℝ} {W : Weights n}

theorem Seen.few (h : Seen T K t H A u F Z W) (ht : t≤T) :
    ((hot t A F).card:ℝ) ≤ H := h.valid _ ht F h.interval

theorem Seen.shift (h : Seen T K t H A u F Z W) {F' : ℕ → Path n K} {Z' : ℕ → ℝ}
    (hf : ∀ j<t,F' j=F j) (hz : ∀ j<t,Z' j=Z j) : Seen T K t H A u F' Z' W := by
  have same (i : Label n) (r j) (hj : j≤t) : tally A F' i r j = tally A F i r j :=
    sum_congr rfl (fun k hk => by rw [hf k ((mem_Ico.mp hk).2.trans_le hj)])
  refine ⟨h.valid,h.weight,?_,?_,?_⟩
  · intro j hj
    rw [hf j hj,hz j hj,h.pay j hj]
  · intro i hi r hr
    rw [same i r t le_rfl];exact h.tail i hi r hr
  intro i hi r j hr hj
  rw [same i r j hj];exact h.interval i hi r j hr hj

theorem Seen.extend [NeZero n] (op : Staged n T K) (ht : t<T)
    (h : Seen T K t H A u F Z W) {W' : Weights n} (hw : Healthy W')
    (pay : center A (F t) = Z t)
    (g : ∀ i∈u,dev A (F t) i ≤ token T K (t+1) W' i - token T K t W i) :
    Seen T K (t+1) H A u F Z W' := by
  have next (i) (hi : i∈u) (r) (hr : r≤t+1) : tally A F i r (t+1) ≤ token T K (t+1) W' i := by
    rcases Nat.lt_or_eq_of_le hr with lt|rfl
    · have l := Nat.le_of_lt_succ lt
      rw [tally_next A F i l]
      linarith only [h.tail i hi r l,g i hi]
    simpa [tally] using (op.1 (t+1) ht W' hw i).1
  refine ⟨h.valid,hw,?_,next,?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact h.pay _ lt
    exact pay
  intro i hi r j hr hj
  rcases Nat.lt_or_eq_of_le hj with lt|rfl
  · exact h.interval _ hi r j hr (Nat.le_of_lt_succ lt)
  exact (next i hi r hr).trans (op.1 (t+1) ht W' hw i).2

/- A screen may use time-dependent numbers of batches, in particular for
periodic reviews. All fresh choices in a stage are made on its old fibre. -/
structure Channel (n J T K N : ℕ) (c H : ℝ) (init : ℕ → ℝ) (inc accuracy : ℝ) (R : ℕ → ℕ) where
  Meter : ℕ → Type
  team : {t : ℕ} → Meter t → Team n
  bank : {t : ℕ} → Board n → (ℕ → Path n K) → Weights n → Meter t → ℝ
  seed : Team n → Meter 0
  first : ∀ u, team (seed u) = u
  start : ∀ A (u : Team n) F, bank A F (fun _ => 1) (seed u) ≤ init u.card
  stable : ∀ {t} A F F' W (v : Meter t), (∀ j<t,F' j=F j) → bank A F' W v = bank A F W v
  floor : ∀ {t}, t≤T → ∀ A F W (v : Meter t), Healthy W → ((hot t A F).card:ℝ) ≤ H →
    0 ≤ bank A F W v ∧ (1 > bank A F W v → (team v).card ≤ N)
  move : ∀ {t}, t<T → ∀ (F : ℕ → Path n K) (Z : ℕ → ℝ) (W W' : Weights n)
    (v : Meter t) (S : Grid n J → Prop), (∀ a,S a → ∀ j≤t,center (board a) (F j) = Z j) →
    (∀ a,S a → ∀ i∈team v,dev (board a) (F t) i ≤ token T K (t+1) W' i - token T K t W i) →
    (∀ a,S a → Healthy W') →
    On S (R t) c (fun a => bank (board a) F W v+inc)
      (fun a (v' : {w : Meter (t+1) // team v ⊆ team w}) => bank (board a) F W' v'.val)
  finish : ∀ A F (Z : ℕ → ℝ) W (v : Meter T), Healthy W → ((hot T A F).card:ℝ) ≤ H →
    (∀ j<T,center A (F j) = Z j) → bank A F W v < 1 →
    |(∑ j ∈ range T,Z j)/T-Paper01.Upper.IntervalSolver.gameValue (realGame A)| ≤ accuracy

#print axioms Seen.extend
#print axioms Seen.shift
#print axioms Channel
end
end Review

