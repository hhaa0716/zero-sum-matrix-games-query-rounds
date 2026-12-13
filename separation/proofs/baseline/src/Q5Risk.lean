import Q5Test

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {b H d z : ℝ}
def shrink (b : ℝ) := exp (-2*b)
def filtered (A : Board n) (f : Path n M) (μ : Label n → ℝ)
    (u v : Finset (Label n)) (d b H : ℝ) :=
  (v.card:ℝ) ≤ H+n*shrink b ∧ weight μ (miss A f u v d) ≤ shrink b

theorem test_estimate (hd : 0<d) (hb : 1≤b) (hM : 0<M) (hJ : 0<J)
    (x : Grid n J) (f : Path n M) (u : Finset (Label n))
    {μ : Label n → ℝ} (hm : light μ) :
    let P := tuple (tries d b) (uniform M)
    let A := board x
    let F := keep A f u d (center A f) (k:=tries d b)
    E P (fun a => (((F a) \ exc d A f).card:ℝ)) ≤ 2*n*exp (-6*b) ∧
    E P (fun a => weight μ (miss A f u (F a) d)) ≤ 2*exp (-6*b) := by
  intro p A F
  have hp : Prob p := iid_prob (uniform_prob hM) _
  have est (i : Label n) := tails hd hb hM
    (v:=fun t => score A (f t) i) (fun t => score_ok hJ x (f t) i) (level (center A f) i)
  constructor
  · simp only [card_mark]
    rw [E_sum]
    apply le_trans (b:=∑ _i : Label n, exp (-6*b))
    · apply sum_le_sum
      intro i _
      apply le_trans _ (est i).1
      apply E_mono hp
      intro a
      apply mark_mono
      intro h
      obtain ⟨hi,lo⟩ := mem_sdiff.mp h
      exact ⟨le_of_not_gt (fun y => lo (mem_filter.mpr ⟨mem_univ _,y⟩)), (mem_filter.mp hi).2⟩
    simp [Label]
  · simp only [weight_mark]
    rw [E_sum]
    apply le_trans (b:=∑ i, μ i*exp (-6*b))
    · apply sum_le_sum
      intro i _
      rw [E_mul]
      apply mul_le_mul_of_nonneg_left _ (hm.1 i)
      apply le_trans _ (est i).2
      apply E_mono hp
      intro a
      apply mark_mono
      intro h
      obtain ⟨hi,lo⟩ := mem_sdiff.mp h
      obtain ⟨y,w⟩ := mem_inter.mp hi
      exact ⟨(mem_filter.mp y).2,fun k => lo (mem_filter.mpr ⟨w,k⟩)⟩
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right hm.2 (exp_pos _).le

theorem test_error [NeZero n] (hd : 0<d) (hb : 1≤b) (hM : 0<M) (hJ : 0<J)
    (x : Grid n J) (f : Path n M) (u : Finset (Label n))
    {μ : Label n → ℝ} (hm : light μ) (h : ((exc d (board x) f).card:ℝ) ≤ H) :
    let P := tuple (tries d b) (uniform M)
    let A := board x
    let F := keep A f u d (center A f) (k:=tries d b)
    E P (fun a => mark (¬ filtered A f μ u (F a) d b H)) ≤ 4*shrink b := by
  intro p A F
  have hp : Prob p := iid_prob (uniform_prob hM) _
  obtain ⟨first,second⟩ := test_estimate hd hb hM hJ x f u hm
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have bp : 0 < shrink b := exp_pos _
  apply le_of_mul_le_mul_left _ (mul_pos npos bp)
  rw [←E_mul]
  apply le_trans (b:=E p (fun a => (((F a) \ exc d A f).card:ℝ)+
    (n:ℝ)*weight μ (miss A f u (F a) d)))
  · apply E_mono hp
    intro a
    have val := weight_nn hm (miss A f u (F a) d)
    unfold mark
    split
    · rename_i y
      rw [mul_one]
      by_cases hi : weight μ (miss A f u (F a) d) ≤ shrink b
      · have big : H+n*shrink b < ((F a).card:ℝ) :=
          lt_of_not_ge (fun g => y ⟨g,hi⟩)
        have le : ((F a).card:ℝ) ≤ (((F a) \ exc d A f).card:ℝ) + ((exc d A f).card:ℝ) := by
          exact_mod_cast (show (F a).card ≤ ((F a) \ exc d A f).card + (exc d A f).card by
            have w := card_le_card (show F a ⊆ (F a \ exc d A f) ∪ exc d A f by
              intro i hi
              by_cases y : i ∈ exc d A f
              · exact mem_union_right _ y
              exact mem_union_left _ (mem_sdiff.mpr ⟨hi,y⟩))
            exact w.trans (card_union_le _ _))
        change ((exc d A f).card:ℝ) ≤ H at h
        linarith [mul_nonneg npos.le val]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_of_not_ge hi) npos.le)
    · rw [mul_zero]
      positivity
  rw [E_add,E_mul]
  apply le_trans (add_le_add first (mul_le_mul_of_nonneg_left second npos.le))
  have le : exp (-6*b) ≤ shrink b * shrink b := by
    rw [shrink,←exp_add]
    apply exp_monotone
    linarith
  linarith only [mul_le_mul_of_nonneg_left le npos.le]

def rate (d : ℝ) := 4/d^2+1

theorem screen [NeZero n] (hd : 0<d) (hb : 1≤b) (hM : 0<M) (hJ : 0<J)
    (f : Path n M) (u : Finset (Label n)) (z H : ℝ) (μ : Grid n J → Label n → ℝ)
    (hm : ∀ x,light (μ x)) :
    Can 1 (rate d*b*u.card) (4*shrink b)
      (fun (x : Grid n J) v => center (board x) f = z →
        ((exc d (board x) f).card:ℝ) ≤ H → filtered (board x) f (μ x) u v d b H) := by
  let p := tuple (tries d b) (uniform M)
  have hp : Prob p := iid_prob (uniform_prob hM) _
  apply Can.random p hp (fun a => Plan.one (visited (f ∘ a) u)
    (fun x => keep (board x) f u d z a) (keep_known f u d z a))
  intro x
  have c (a : Fin (tries d b) → Fin M) :
      ((visited (f ∘ a) u).card:ℝ) ≤ rate d*b*u.card := by
    apply le_trans (Nat.cast_le.mpr (visited_card _ _))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (tries_le hd hb) (by positivity)
  simp only [Plan.bad,Plan.one,paid,sum_range_one,c,true_and]
  by_cases good : center (board x) f = z ∧ ((exc d (board x) f).card:ℝ) ≤ H
  · obtain ⟨rfl,lo⟩ := good
    have h := test_error hd hb hM hJ x f u (hm x) lo
    refine le_trans (E_mono hp ?_) h
    intro i
    dsimp only [mark]
    split <;> split <;> norm_num
    rename_i y g
    exact y (fun _ _ => of_not_not g)
  have yes (a : Fin (tries d b) → Fin M) (y : center (board x) f = z)
      (lo : ((exc d (board x) f).card:ℝ) ≤ H) :
      filtered (board x) f (μ x) u (keep (board x) f u d z a) d b H := (good ⟨y,lo⟩).elim
  simp only [if_pos (yes _),E_const hp]
  unfold shrink;positivity

#print axioms screen
end
end Review

