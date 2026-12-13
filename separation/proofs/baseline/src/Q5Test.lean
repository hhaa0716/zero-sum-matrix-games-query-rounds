import Q5Seed

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {d z b : ℝ}

def tries (d b : ℝ) := ⌈4*b/d^2⌉₊

theorem tries_pos (hd : 0<d) (hb : 1≤b) : 0 < tries d b :=
  Nat.ceil_pos.mpr (by
    have : 0 < b := by linarith
    positivity)

theorem tries_le (hd : 0<d) (hb : 1≤b) : (tries d b:ℝ) ≤ (4/d^2+1)*b := by
  have : 0 < b := by linarith
  have y : (tries d b:ℝ) < 4*b/d^2+1 := Nat.ceil_lt_add_one (by positivity)
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  linarith

def accept (d z : ℝ) (a : Fin k → Fin M) (v : Fin M → ℝ) :=
  z+2*d < Batch2.empirical (bag a) v

theorem tails (hd : 0<d) (hb : 1≤b) (hM : 0<M)
    {v : Fin M → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    E (tuple (tries d b) (uniform M))
      (fun a => mark (E (uniform M) v - z ≤ d ∧ accept d z a v)) ≤ exp (-6*b) ∧
    E (tuple (tries d b) (uniform M))
      (fun a => mark (3*d < E (uniform M) v - z ∧ ¬ accept d z a v)) ≤ exp (-6*b) := by
  let r := tries d b
  have hr := tries_pos hd hb
  have step : 4*b ≤ r*d^2 := (div_le_iff₀ (by positivity : 0 < d^2)).mp (Nat.le_ceil _)
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hi : (4*r*d)^2/(8*r)-4*r*d^2 ≤ -6*b := by
    rw [show (4*r*d)^2/(8*r)-4*r*d^2 = -(2*r*d^2) by field_simp;ring]
    linarith
  constructor
  · apply le_trans _ (exp_monotone hi)
    apply chernoff (uniform_prob hM) hv hr
    intro a
    dsimp only [mark,accept]
    split
    · rename_i e
      refine Or.inr ⟨rfl,?_⟩
      have y : d ≤ Batch2.empirical (bag a) v - E (uniform M) v := by linarith [e.1,e.2]
      nlinarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ 4*r*d by positivity)]
    exact Or.inl rfl
  · rw [← neg_sq (4*r*d)] at hi
    apply le_trans _ (exp_monotone hi)
    apply chernoff (uniform_prob hM) hv hr
    intro a
    dsimp only [mark,accept]
    split
    · rename_i e
      refine Or.inr ⟨rfl,?_⟩
      have y : d ≤ E (uniform M) v - Batch2.empirical (bag a) v :=
        by linarith [e.1,le_of_not_gt e.2]
      nlinarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ 4*r*d by positivity)]
    exact Or.inl rfl

def keep (A : Board n) (f : Path n M) (u : Finset (Label n)) (d z : ℝ)
    (a : Fin k → Fin M) :=
  u.filter (fun i => accept d (level z i) a (fun t => score A (f t) i))

theorem keep_known (f : Path n M) (u : Finset (Label n)) (d z : ℝ)
    (a : Fin k → Fin M) (x y : Grid n J)
    (h : ∀ i ∈ visited (f ∘ a) u,board x i = board y i) :
    keep (board x) f u d z a = keep (board y) f u d z a := by
  unfold keep
  apply filter_congr
  intro i hi
  have e (j : Fin k) : score (board x) (f (a j)) i = score (board y) (f (a j)) i :=
    score_eq (f ∘ a) h hi j
  simp only [accept,emp_eq,e]

def miss (A : Board n) (f : Path n M) (u v : Finset (Label n)) (d : ℝ) :=
  (exc (3*d) A f ∩ u) \ v

def weight (μ : Label n → ℝ) (u : Finset (Label n)) := ∑ i ∈ u, μ i
def light (μ : Label n → ℝ) := (∀ i,0≤μ i) ∧ ∑ i,μ i ≤ 2

theorem weight_nn {μ : Label n → ℝ} (p : light μ) (u : Finset (Label n)) :
    0 ≤ weight μ u := sum_nonneg fun i _ => p.1 i
theorem weight_le {μ : Label n → ℝ} (p : light μ)
    {u v : Finset (Label n)} (h : u ⊆ v) :
    weight μ u ≤ weight μ v := sum_le_sum_of_subset_of_nonneg h (fun i _ _ => p.1 i)
theorem weight_join {μ : Label n → ℝ} (p : light μ) (u v : Finset (Label n)) :
    weight μ (u ∪ v) ≤ weight μ u + weight μ v := by
  have e : weight μ (u ∪ v) + weight μ (u ∩ v) = weight μ u + weight μ v :=
    sum_union_inter
  linarith [weight_nn p (u ∩ v)]

theorem weight_mark (μ : Label n → ℝ) (u : Finset (Label n)) :
    weight μ u = ∑ i,μ i * mark (i ∈ u) := by
  simp [weight,mark]
theorem card_mark {X : Type} [Fintype X] (u : Finset X) :
    (u.card:ℝ) = ∑ i,mark (i ∈ u) := by
  classical
  have h (i : X) : mark (i ∈ u) = if i ∈ u then 1 else 0 := by simp [mark]
  simp only [h,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

#print axioms keep_known
#print axioms tails
end
end Review

