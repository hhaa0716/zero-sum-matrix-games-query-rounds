import Q5Comparator
import Q5Design

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

open Paper01.Upper.IntervalSolver
variable {d b L H : ℝ}

structure Piece (n M : ℕ) where
  path : Path n M
  z : ℝ
  active : Finset (Label n)

structure Fair (A : Board n) (D u : Finset (Label n))
    (d L H : ℝ) (p : Piece n M) [NeZero n] : Prop where
  exactZ : center A p.path = p.z
  few : ((exc d A p.path).card:ℝ) ≤ H
  cover : u ⊆ p.active
  add : (p.active.card:ℝ) ≤ u.card+4*n*shrink L
  labels : ∀ i ∈ D, dev A p.path i ≤ 3*d + mark (i ∈ p.active) - mark (i ∈ u)
  value : |p.z - gameValue (realGame A)| ≤ 4*d+weight (cmp A) p.active - weight (cmp A) u

theorem fair [NeZero n] (hd : 0<d) (hM : 0<M) (hJ : 0<J) (good : 2*shrink b ≤ d)
    {x : Grid n J} {D u v w : Finset (Label n)} {f : Path n M} {z : ℝ}
    (hf : safe (board x) d u f) (eq : center (board x) f = z)
    (small : ((exc d (board x) f).card:ℝ) ≤ H)
    (hv : pending (board x) f (cmp (board x)) univ v d L b)
    (hw : (w.card:ℝ) ≤ 2*n*shrink L ∧ ∀ i ∈ D, i ∉ w → dev (board x) f i ≤ 3*d) :
    Fair (board x) D u d L H ⟨f,z,u ∪ (v ∪ w)⟩ := by
  let a := u ∪ (v ∪ w)
  have sub : u ⊆ a := subset_union_left
  have hi (i : Label n) : dev (board x) f i ≤ 1 := dev_le hJ hM _ _ i
  refine ⟨eq,small,sub,?_,?_,?_⟩
  · have c : (a.card:ℝ) ≤ u.card+((v.card:ℝ)+w.card) := by
      exact_mod_cast (card_union_le u (v ∪ w)).trans
        (Nat.add_le_add_left (card_union_le v w) u.card)
    change (a.card:ℝ) ≤ _
    linarith [hv.1,hw.1]
  · intro i hi'
    change dev (board x) f i ≤ 3*d + mark (i ∈ a) - mark (i ∈ u)
    unfold mark
    by_cases yes : i ∈ u
    · rw [if_pos yes,if_pos (sub yes)]
      linarith [hf i yes]
    rw [if_neg yes]
    split
    · linarith [hi i]
    rename_i no
    have ne : i ∉ w := fun h => no (mem_union_right _ (mem_union_right _ h))
    linarith [hw.2 i hi' ne]
  let A := board x
  let bad := miss A f univ v d
  have devs (i : Label n) :
      dev A f i ≤ 3*d + mark (i ∈ ((a \ u) ∪ bad)) := by
    unfold mark
    split
    · change dev (board x) f i ≤ _
      linarith [hi i]
    rename_i no
    rw [add_zero]
    by_cases yes : i ∈ u
    · exact (hf i yes).trans (by linarith)
    by_contra! h
    by_cases hv' : i ∈ v
    · exact no (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_union_right _ (mem_union_left _ hv'),yes⟩))
    exact no (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,hv'⟩))
  have cmp_bd := cmp_error hM A f _ _ devs
  have join := weight_join (cmp_light A) (a \ u) bad
  have mass : weight (cmp A) (a \ u) + weight (cmp A) u = weight (cmp A) a :=
    sum_sdiff sub
  have small' : weight (cmp A) bad ≤ 2*shrink b := hv.2
  change |z-gameValue (realGame A)| ≤ 4*d+weight (cmp A) a - weight (cmp A) u
  change center A f = z at eq
  rw [←eq]
  linarith only [join,mass,small',good,cmp_bd]

def stageCost (n M : ℕ) (q d L b : ℝ) (D : Finset (Label n)) :=
  q + (M + ((rate d*b*(2*n) + 4*rate d*n*exp (-b)) + rate d*L*D.card))

theorem stage [NeZero n] (hd : 0<d) (hb : 1≤b) (hL : 1≤L) (hM : 0<M) (hJ : 0<J)
    (hH : 0<H) (small : H ≤ n*shrink L) (rare : H*shrink L < 1)
    (good : 2*shrink b ≤ d) (eb : 8*shrink b ≤ e) (el : 4*shrink L ≤ e)
    (oracle : Oracle n J M m r q e d)
    (steps : RoundBudget.star L < RoundBudget.star b + k)
    (D u : Finset (Label n)) (hu : u.card ≤ m) :
    Can (r+(1+((1+k)+1))) (stageCost n M q d L b D) (3*e)
      (fun (x : Grid n J) (p : Piece n M) => covers M d H (board x) u →
        Fair (board x) D u d L H p) := by
  have c : ((univ : Finset (Label n)).card:ℝ) = 2*n := by simp [Label]
  apply Can.mono (q:=stageCost n M q d L b D)
    (e:=e+(0+(8*shrink b + 4*shrink L))) (R:=fun (x : Grid n J) (p : Piece n M) =>
      covers M d H (board x) u → Fair (board x) D u d L H p) _ le_rfl
    (by linarith) (fun _ _ => id)
  unfold stageCost
  rw [←c]
  apply (oracle u hu).bind
  intro f
  apply (get_center f).bind
  intro z
  apply (chain hd hb hM hJ small f univ z (fun x => cmp (board x))
    (fun x => cmp_light _) k steps).bind
  intro v
  apply (designated hd hL hM hJ hH small rare f D z).map
    (fun w => ⟨f,z,u ∪ (v ∪ w)⟩)
  intro x w hw hv eq hf cov
  have low := cov f hf
  exact fair hd hM hJ good hf eq low (hv eq low) (hw eq low)

#print axioms fair
#print axioms stage
end
end Review

