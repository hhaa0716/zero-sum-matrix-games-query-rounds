import PaperSeven

namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n T K N : ℕ} [NeZero n]

/-- A fixed finite source for sampling the chooser at any reachable stage.
The source and its law are common to all boards and external procedures. -/
structure Coins (C : chooser n T K N) (G : Type) [Fintype G] where
  p : G → ℝ
  prob : Prob p
  reach : ℕ → Input n → Prop
  start : ∀ u : Team n, reach 0 (fresh u K).I
  next : ∀ (t : ℕ) (I : Input n), reach t I → eligible T N t I → ∀ (g : Ticket T K t N I)
    (a : Grid n T) (u : Team n), reach (t+1) ⟨((tool g).out a).W, u⟩
  pick : ∀ (t : ℕ) (I : Input n), eligible T N t I → G → Ticket T K t N I
  exactLaw : ∀ (t : ℕ) (I : Input n) (h : eligible T N t I), reach t I → ∀ f : Ticket T K t N I → ℝ,
    E p (fun z => f (pick t I h z)) = E (C t I h).val f

section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : ι → Type} [∀ i, Fintype (J i)]

private theorem table_prob (q : ∀ i, J i → ℝ) (hq : ∀ i, Prob (q i)) :
    Prob (fun z : ∀ i, J i => ∏ i, q i (z i)) := by
  refine ⟨fun z => prod_nonneg (fun i _ => (hq i).1 (z i)), ?_⟩
  change (∑ z : ∀ i, J i, ∏ i, q i (z i)) = 1
  rw [← Fintype.prod_sum q]
  exact prod_eq_one fun i _ => (hq i).2

private theorem table_marginal (q : ∀ i, J i → ℝ) (hq : ∀ i, Prob (q i))
    (j : ι) (f : J j → ℝ) :
    E (fun z : ∀ i, J i => ∏ i, q i (z i)) (fun z => f (z j)) = E (q j) f := by
  let v : ∀ i, J i → ℝ := Function.update (fun _ _ => 1) j f
  have atj : v j = f := Function.update_self ..
  have away (i : ι) (hi : i ≠ j) : v i = fun _ => 1 := Function.update_of_ne hi _ _
  have node (z : ∀ i, J i) : (∏ i, v i (z i)) = f (z j) := by
    rw [Fintype.prod_eq_single j (fun i hi => by rw [away i hi]), atj]
  have joint : E (fun z : ∀ i, J i => ∏ i, q i (z i)) (fun z => ∏ i, v i (z i)) =
      ∏ i, E (q i) (v i) := by
    unfold E
    rw [Fintype.prod_sum (fun i a => q i a * v i a)]
    simp only [prod_mul_distrib]
  simp only [node] at joint
  rw [joint, Fintype.prod_eq_single j, atj]
  intro i hi
  rw [away i hi, E_const (hq i)]

end

/-- Over-approximate the reachable pages by retaining just the chooser input,
allowing a new grid and any set of labels at each stage. This finite set does
not depend on the board, the designated labels or the external program. -/
private def pool (n T K N : ℕ) [NeZero n] : ℕ → Finset (Input n)
  | 0 => univ.image (fun u : Team n => (fresh u K).I)
  | t+1 => (pool n T K N t).biUnion fun I =>
      univ.biUnion fun g : Ticket T K t N I =>
      univ.biUnion fun a : Grid n T =>
      univ.image fun u : Team n => (⟨((tool g).out a).W, u⟩ : Input n)

private theorem supported {B : Type} [Fintype B] (p : B → ℝ) (hp : Prob p) : Nonempty B := by
  by_contra h
  let _ : IsEmpty B := ⟨fun b => h ⟨b⟩⟩
  have hmass : ∑ b, p b = 1 := hp.2
  rw [Fintype.sum_empty] at hmass
  exact zero_ne_one hmass

/-- One finite draw presamples a ticket for each eligible input in the finite
pool. The caller uses just one entry of this table and a fresh draw at each
successive stage. The distribution is exact, with no rounding of weights. -/
theorem coins_exist (C : chooser n T K N) :
    ∃ (G : Type) (_ : Fintype G), Nonempty (Coins C G) := by
  let S := ((range T).sigma (pool n T K N)).filter fun p => eligible T N p.1 p.2
  let J := fun p : ↥S => Ticket T K p.val.1 N p.val.2
  let G := ∀ p, J p
  let q : ∀ p, J p → ℝ := fun p =>
    (C p.val.1 p.val.2 (mem_filter.mp p.property).2).val
  have hq (p : ↥S) : Prob (q p) :=
    (C p.val.1 p.val.2 (mem_filter.mp p.property).2).property.1
  let idx (t : ℕ) (I : Input n) (e : eligible T N t I) (h : I ∈ pool n T K N t) : ↥S :=
    ⟨⟨t, I⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr e.1, h⟩, e⟩⟩
  let pick (t : ℕ) (I : Input n) (e : eligible T N t I) (z : G) : Ticket T K t N I :=
    if h : I ∈ pool n T K N t then z (idx t I e h)
    else Classical.choice (supported _ (C t I e).property.1)
  refine ⟨G, inferInstance, ⟨⟨_, table_prob q hq,
    fun t I => I ∈ pool n T K N t, ?_, ?_, pick, ?_⟩⟩⟩
  · intro u
    rw [pool]
    exact mem_image_of_mem _ (mem_univ u)
  · intro t I hi _ g a u
    rw [pool]
    exact mem_biUnion.mpr ⟨I, hi, mem_biUnion.mpr ⟨g, mem_univ _,
      mem_biUnion.mpr ⟨a, mem_univ _, mem_image_of_mem _ (mem_univ u)⟩⟩⟩
  · intro t I e h f
    simp only [pick, dif_pos h]
    exact table_marginal q hq (idx t I e h) f

section Tape
variable {G H : Type} [Fintype G] [Fintype H] {j : ℕ}

/-- A stage uses independent sources for its ticket and the joint screen. -/
def pairLaw (p : G → ℝ) (q : H → ℝ) (z : G × H) := p z.1 * q z.2

theorem pairLaw_prob {p : G → ℝ} {q : H → ℝ} (hp : Prob p) (hq : Prob q) :
    Prob (pairLaw p q) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairLaw, ← mul_sum, hq.2, mul_one]
  exact hp.2

private theorem split_tuple {Y : Type} [Fintype Y] (j : ℕ) (p : Y → ℝ)
    (f : (Fin (j+1) → Y) → ℝ) :
    E (tuple (j+1) p) f = E p (fun y => E (tuple j p) (fun a => f (Fin.cons y a))) := by
  unfold E
  let e := Fin.consEquiv (fun _ : Fin (j+1) => Y)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change tuple (j+1) p (Fin.cons y a) * f (Fin.cons y a) =
    p y * (tuple j p a * f (Fin.cons y a))
  rw [tuple, Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,tuple,mul_assoc]

/-- Expose only the current pair, leaving the full independent tail for
the continuation. The test function may observe every subsequent stage. -/
theorem pairLaw_step (p : G → ℝ) (q : H → ℝ) (f : (Fin (j+1) → G × H) → ℝ) :
    E (tuple (j+1) (pairLaw p q)) f =
    E p (fun g => E q (fun h => E (tuple j (pairLaw p q)) (fun z => f (Fin.cons (g,h) z)))) := by
  rw [split_tuple]
  unfold E
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro g _
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  exact mul_assoc (p g) (q h) _

end Tape

#check pairLaw_prob
#check pairLaw_step
#print axioms pairLaw_prob
#print axioms pairLaw_step
#check Coins
#check coins_exist
#print axioms coins_exist
end
end Review.Scan.OpenRule
