import Q5Terminal
import Q5Tax

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {H E₀ F₀ V : ℝ} {R : ℕ → ℕ}

structure Line (n J T K : ℕ) [NeZero n] (s : Tuning T) (V E₀ F₀ d : ℝ) (R : ℕ → ℕ) where
  Data : ℕ → Type
  first : Bool → Data 0
  kept : {t : ℕ} → Data t → Bool
  seed : ∀ b, kept (first b) = b
  cost : {t : ℕ} → Board n → (ℕ → Path n K) → Label n → Data t → ℝ → ℝ → ℝ
  risk : {t : ℕ} → Board n → (ℕ → Path n K) → Label n → Data t → ℝ → ℝ
  pos : ∀ {t}, t≤T → ∀ A F i (v : Data t) z,0 ≤ risk A F i v z
  low : ∀ {t}, t≤T → ∀ A F i (v : Data t) w z, 0≤w →
    w*risk A F i v z + (s.P*mark (kept v=true ∧ i ∉ hot t A F) - V*T*mark (i ∈ hot t A F)) ≤
      cost A F i v w z
  initial : ∀ A F i y w z,0≤w → 0≤z →
    cost A F i (first y) w z ≤ w*s.d+s.P*mark (y=true)
  stable : ∀ {t} A F F' i (v : Data t) w z, (∀ j<t,F' j=F j) →
    cost A F' i v w z = cost A F i v w z
  final : ∀ A F i (v : Data T) z, z∈Set.Icc (0:ℝ) (1/8) →
    tally A F i 0 T ≤ risk A F i v z + d
  step : ∀ {t}, t<T → ∀ (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (v : Data t)
    (z z' : ℝ) (S : Grid n J → Prop), (∀ a,S a → ∀ j≤t,center (board a) (F j) = Z j) →
    (∀ a,S a → kept v=true → dev (board a) (F t) i ≤ z'-z) →
    (∀ a,S a → 0≤z') →
    On S (R t) s.c (fun a => cost (board a) F i v (cmp (board a) i) z +
      (E₀ + cmp (board a) i*F₀))
      (fun a (y : {x : Data (t+1) // kept v=true → kept x=true}) =>
        cost (board a) F i y.val (cmp (board a) i) z')

namespace Line
variable [NeZero n] {s : Tuning T} (L : Line n J T K s V E₀ F₀ d R)
def team (u : Label n → L.Data t) := univ.filter (fun i => L.kept (u i) = true)

def bank (H : ℝ) (A : Board n) (F : ℕ → Path n K) (W : Weights n) (u : Label n → L.Data t) :=
  (∑ i, L.cost A F i (u i) (cmp A i) (token T K t W i)) + V*T*H

def errorTerm (A : Board n) (F : ℕ → Path n K) (W : Weights n) (u : Label n → L.Data t) :=
  E (cmp A) (fun i => L.risk A F i (u i) (token T K t W i))

theorem bank_le (hV : 0≤V) (ht : t≤T) (A : Board n) (F : ℕ → Path n K)
    (W : Weights n) (u : Label n → L.Data t) (hotBound : ((hot t A F).card:ℝ) ≤ H) :
    L.errorTerm A F W u + s.P*((L.team u \ hot t A F).card:ℝ) ≤ L.bank H A F W u := by
  have sum := sum_le_sum (s:=univ) (fun i _ => L.low ht A F i (u i) _ (token T K t W i)
    ((cmp_light A).1 i))
  have mark_eq (i) : mark (L.kept (u i)=true ∧ i ∉ hot t A F) =
      mark (i ∈ L.team u \ hot t A F) := by simp [team]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,mark_eq,←card_mark] at sum
  unfold errorTerm E bank
  linarith only [sum,mul_le_mul_of_nonneg_left hotBound
    (show 0 ≤ V*T by positivity)]

theorem admissible (hV : 0≤V) (ht : t≤T) (A : Board n) (F : ℕ → Path n K)
    (W : Weights n) (u : Label n → L.Data t) (small : ((hot t A F).card:ℝ) ≤ H) {N : ℕ}
    (cap : 1≤s.P*((N:ℝ)-H)) :
    0 ≤ L.bank H A F W u ∧ (1 > L.bank H A F W u → (L.team u).card ≤ N) := by
  have e : 0≤L.errorTerm A F W u := sum_nonneg (s:=univ) fun i _ =>
    mul_nonneg ((cmp_light A).1 i) (L.pos ht A F i (u i) (token T K t W i))
  have v := L.bank_le hV ht A F W u small
  refine ⟨le_trans (add_nonneg e (mul_nonneg s.pp.le (Nat.cast_nonneg _))) v,?_⟩
  intro low
  by_contra! lg
  have size : ((L.team u).card:ℝ) ≤ ((L.team u \ hot t A F).card:ℝ) + ((hot t A F).card:ℝ) := by
    exact_mod_cast (show (L.team u).card ≤ (L.team u \ hot t A F).card + (hot t A F).card by
      rw [card_sdiff]
      have := card_le_card (show hot t A F ∩ L.team u ⊆ hot t A F from inter_subset_left)
      omega)
  have gap : N-H ≤ ((L.team u \ hot t A F).card:ℝ) :=
    by linarith [(Nat.cast_lt (α:=ℝ)).mpr lg]
  linarith only [cap,e,low,v,mul_le_mul_of_nonneg_left gap s.pp.le]

#print axioms admissible
end Line
end
end Review

