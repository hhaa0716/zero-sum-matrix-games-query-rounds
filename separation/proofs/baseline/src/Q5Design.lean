import Q5Chain
import Q5Oracle

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

variable {d L H z : ℝ}
def spikes (H : ℝ) (u : Finset (Label n)) (i : Label n) : ℝ :=
  if (u.card:ℝ) ≤ H ∧ i ∈ u then 1/H else 0

theorem spikes_light (u : Finset (Label n)) (hH : 0<H) : light (spikes H u) := by
  refine ⟨fun i => by unfold spikes;split <;> positivity,?_⟩
  by_cases y : (u.card:ℝ) ≤ H
  · simp only [spikes,y,true_and,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact le_trans ((div_le_one hH).mpr y) (by norm_num)
  simp [spikes,y]

theorem designated [NeZero n] (hd : 0<d) (hL : 1≤L) (hM : 0<M) (hJ : 0<J)
    (hH : 0<H) (small : H ≤ n*shrink L) (rare : H*shrink L < 1)
    (f : Path n M) (u : Finset (Label n)) (z : ℝ) :
    Can 1 (rate d*L*u.card) (4*shrink L) (fun (x : Grid n J) (v : Finset (Label n)) =>
      center (board x) f = z → ((exc d (board x) f).card:ℝ) ≤ H →
      (v.card:ℝ) ≤ 2*n*shrink L ∧ ∀ i ∈ u, i ∉ v → dev (board x) f i ≤ 3*d) := by
  let μ := fun x : Grid n J => spikes H (exc d (board x) f)
  apply (screen hd hL hM hJ f u z H μ (fun x => spikes_light _ hH)).mono le_rfl le_rfl
  intro x v hv eq sm
  obtain ⟨hi,w⟩ := hv eq sm
  refine ⟨by linarith,?_⟩
  intro i hi' miss'
  by_contra! high
  have mem : i ∈ miss (board x) f u v d := mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,high⟩,hi'⟩,miss'⟩
  have le : 1/H ≤ shrink L := by
    have ha : μ x i ≤ weight (μ x) (miss (board x) f u v d) :=
      single_le_sum (f:=μ x) (fun j _ => (spikes_light _ hH).1 j) mem
    have e : i ∈ exc d (board x) f := mem_filter.mpr ⟨mem_univ _,by linarith⟩
    simpa only [μ,spikes,sm,e,and_self,if_true] using ha.trans w
  linarith [(div_le_iff₀ hH).mp le]

theorem get_center (f : Path n M) :
    Can 1 (M:ℝ) 0 (fun (a : Grid n J) z => center (board a) f = z) := by
  let D := univ.image f
  have h (a b : Grid n J) (h : ∀ c ∈ D,board a c = board b c) :
      center (board a) f = center (board b) f := by
    have e (t) : Thin.play (board a) (f t) = Thin.play (board b) (f t) :=
      congrArg Rat.cast (h (f t) (mem_image_of_mem f (mem_univ t)))
    simp only [center,e]
  intro w _
  have size : D.card ≤ M := card_image_le.trans (by simp)
  refine ⟨Plan.one D (fun a => center (board a) f) h,?_⟩
  simp [Plan.bad,Plan.one,paid,size,E]

def prescribed (rows cols : Finset (Fin n)) :=
  rows.image (fun i => (true,i)) ∪ cols.image (fun i => (false,i))

theorem prescribed_card (rows cols : Finset (Fin n)) :
    (prescribed rows cols).card ≤ rows.card+cols.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

#print axioms designated
#print axioms get_center
end
end Review

