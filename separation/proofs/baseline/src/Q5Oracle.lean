import Q5Path
import Q5Amplify
import W4Main

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Paper01.Upper.IntervalSolver
variable {d : ℝ} {P : Param m M d}

def safe (A : Board n) (d : ℝ) (u : Finset (Label n)) (f : Path n M) : Prop :=
  ∀ i ∈ u, dev A f i ≤ d

theorem raw_safe [NeZero m] {x : Match P} {a : Grid m J} (hJ : 0<J)
    (r : Reach P (board a) M x) (h : credit P (board a) M x < 1) :
    safe (board a) d univ (fun t : Fin M => x.f t) := by
  obtain ⟨_,⟨rows,cols⟩,_⟩ := (r.terminal hJ).2 h
  have mp := P.mp
  have m : 0 < M := Nat.cast_pos.mp mp
  have diff : (6*P.H+4)/M ≤ d := by
    rw [div_le_iff₀ mp]
    linarith [P.hh,P.goal]
  have v : center (board a) (fun t : Fin M => x.f t) = x.v/M := by
    rw [center,uniform_sum,r.paid,←Fin.sum_univ_eq_sum_range]
  rintro ⟨_|_,i⟩ _
  · have yi := rows i
    simp only [Thin.decode,empirical_mean,←Fin.sum_univ_eq_sum_range,sub_div] at yi
    rw [col_dev m,v,uniform_sum]
    exact (sub_le_comm.mpr yi).trans diff
  · have yi := cols i
    simp only [Thin.decode,empirical_mean,←Fin.sum_univ_eq_sum_range,add_div] at yi
    rw [row_dev,v,uniform_sum]
    rw [add_div] at diff
    exact (sub_le_iff_le_add'.mpr yi).trans diff

theorem raw_tree [NeZero m] (T : FullTree P r) (hJ : 0<J) :
    Can (3*r) (4*charge P) (1/8)
      (fun (a : Grid m J) (f : Path m M) => safe (board a) d univ f) := by
  apply Can.of_prob (by norm_num)
  intro p hp
  obtain ⟨q,ca,y,obs,reach,count,e⟩ := T J hJ p hp
  let extract := fun v : ShowGame m => fun t : Fin M => v.f t
  let W : Plan m J (3*r) (Path m M) := ⟨q,fun a => extract (see P (y a)),ca,
    fun a b e => congrArg extract (obs a b e)⟩
  refine ⟨W,(E_mono hp ?_).trans e⟩
  intro a
  obtain ⟨nn,_⟩ := (reach a).terminal hJ
  unfold Plan.bad
  split
  · exact le_min zero_le_one nn
  · rename_i miss
    refine le_min le_rfl (le_of_not_gt ?_)
    intro small
    exact miss ⟨count a small,raw_safe hJ (reach a) small⟩

def liftCell (h : Fin m → Fin n) (c : Cell m) : Cell n := (h c.1,h c.2)

theorem dev_lift (A : Board n) (h : Fin m → Fin n) (f : Path m M)
    (s : Bool) (i : Fin m) :
    dev A (liftCell h ∘ f) (s,h i) = dev (A ∘ liftCell h) f (s,i) := by
  cases s <;> rfl

theorem active [NeZero n] (u : Finset (Label n)) (hu : u.card ≤ m) :
    ∃ h : Fin m → Fin n,∀ i ∈ u, ∃ j, h j = i.2 := by
  have small : Fintype.card (↥u) ≤ Fintype.card (Fin m) := by simpa using hu
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le small
  let h := Function.extend f (fun i : ↥u => i.val.2) (fun _ => (0:Fin n))
  refine ⟨h,fun i hi => ⟨f ⟨i,hi⟩,?_⟩⟩
  exact f.injective.extend_apply _ _ _

def Oracle (n J M m r : ℕ) (q e d : ℝ) :=
  ∀ u : Finset (Label n), u.card ≤ m →
    Can r q e (fun (a : Grid n J) (f : Path n M) => safe (board a) d u f)

theorem full_oracle [NeZero n] [NeZero m] (T : FullTree P r) (hJ : 0<J) (k : ℕ) :
    Oracle n J M m (k*(3*r+1)) (k*(4*charge P+2*M*m)) ((1/8)^k) d := by
  have size (f : Path m M) : ((visited f univ).card:ℝ) ≤ 2*M*m := by
    apply le_trans (Nat.cast_le.mpr (visited_card f univ))
    simp only [card_univ,Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast;exact le_of_eq (by ring)
  have check (f : Path m M) (a b : Grid m J)
      (h : ∀ i ∈ visited f univ,board a i = board b i) :
      safe (board a) d univ f ↔ safe (board b) d univ f := by
    simp only [safe,dev_eq f h]
  have W := (raw_tree T hJ).repeatCheck (mul_nonneg (by norm_num) P.cp.le)
    (by norm_num) (fun f => visited f univ) size check k (fun _ => (0,0))
  intro u hu
  obtain ⟨h,hh⟩ := active u hu
  apply (W.subgame (liftCell h)).map (fun f => liftCell h ∘ f)
  rintro a f hf ⟨s,i⟩ hi
  obtain ⟨j,hj⟩ := hh _ hi
  change h j = i at hj
  subst i
  rw [dev_lift]
  exact hf _ (mem_univ _)

#print axioms full_oracle
end
end Review

