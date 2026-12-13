import W4Extend
import W4Loss
import W4Growth
import W4Pay

/-! Convert a local frame on a visible fibre into a three-query script.
Unused grid inputs are extended arbitrarily. Their weights vanish. -/
namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M J t k : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

theorem Walk.backwards {A : Board n} {x y : Match P} (path : Walk P A x k y)
    (r : Reach P A t x) (last : credit P A (t+k) y < 1) :
    credit P A t x < 1 := by
  induction path with
  | start => exact last
  | move p d ih => exact ih (back P A _ _ (p.follow r).time d last)

set_option maxHeartbeats 700000 in
theorem from_frames (U : BlockParam P)
    (make : ∀ {J t k : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {a : I → Grid n J} {x : I → Match P},
      0<J → (∀ i, Reach P (board (a i)) t (x i)) → k≤U.B → t+k≤M →
      ∀ v, (∀ i, see P (x i)=v) → ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ F : Frame (fun i => board (a i)) x k U.K,
        ∑ i, w i * (capLoss P (board (a i)) (t+k) (F.y i) -
          capLoss P (board (a i)) t (x i)) ≤ (∑ i,w i)*((k:ℝ)/(32*M))) :
    Block P U.B := by
  intro J hJ t k ht hk x v w reach nn supp
  have off (a) (ha : see P (x a) ≠ v) : w a = 0 := by
    by_contra e
    exact ha (supp a e)
  by_cases ex : ∃ a, see P (x a) = v
  swap
  · have no := not_exists.mp ex
    have zero : w = 0 := funext fun a => off a (no a)
    refine ⟨fun _ _ => ∅,x,fun a h => (no a h).elim,fun _ _ a _ h => (no a h).elim,
      fun a _ h => (no a h).elim,fun a h => (no a h).elim,?_⟩
    simp [zero]
  let I := {a : Grid n J // see P (x a) = v}
  let : Nonempty I := ⟨⟨ex.choose,ex.choose_spec⟩⟩
  obtain ⟨F,best⟩ := make (a:=fun i : I => i.val) (x:=fun i => x i.val)
    hJ (fun i => reach i.val) hk ht v (fun i => i.property) (fun i => w i.val)
    (fun i => nn i.val)
  let q : Requests n J := fun a =>
    if h : see P (x a) = v then F.queries ⟨a,h⟩ else fun _ => ∅
  let y := fun a => if h : see P (x a) = v then F.y ⟨a,h⟩ else x a
  have qe (i : I) : q i.val = F.queries i := dif_pos i.property
  have ye (i : I) : y i.val = F.y i := dif_pos i.property
  have read (i j : I) {d : ℕ} (h : agree q i.val j.val d) :
      ∀ l<d, sameOn (board i.val) (board j.val) (F.queries i l) := by
    unfold agree at h
    rw [qe i] at h
    exact h
  refine ⟨q,y,?_,?_,?_,?_,?_⟩
  · intro a ha
    rw [show y a = _ from ye ⟨a,ha⟩]
    exact (F.path ⟨a,ha⟩).follow (reach a)
  · intro d _ a b ha hb e
    rw [show q a = _ from qe ⟨a,ha⟩,show q b = _ from qe ⟨b,hb⟩]
    exact F.causal d ⟨a,ha⟩ ⟨b,hb⟩ (read ⟨a,ha⟩ ⟨b,hb⟩ e)
  · intro a b ha hb e
    rw [show y a = _ from ye ⟨a,ha⟩,show y b = _ from ye ⟨b,hb⟩]
    exact F.observed ⟨a,ha⟩ ⟨b,hb⟩ (read ⟨a,ha⟩ ⟨b,hb⟩ e)
  · intro a ha
    let i : I := ⟨a,ha⟩
    rw [show y a = _ from ye i]
    intro last
    refine ⟨(F.path i).backwards (reach a) last,?_⟩
    have bill : (x a).cost + paid q a 3 ≤ (F.y i).cost + (rectangle F.area).card := by
      rw [paid,show q a = _ from qe i]
      exact F.paid i
    have cost : ((x a).cost:ℝ) + paid q a 3 ≤ (F.y i).cost + ((rectangle F.area).card:ℝ) :=
      by exact_mod_cast bill
    have area : ((rectangle F.area).card:ℝ) ≤ 3*((k:ℝ)/M)*charge P :=
      rectangle_charge U (by omega) _ F.count
    linarith only [cost,area]
  have cut (f : Grid n J → ℝ) (hf : ∀ a, see P (x a) ≠ v → f a = 0) :
      ∑ a, f a = ∑ i : I, f i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => see P (x a) = v) f]
    exact (congrArg (_ + ·) (sum_eq_zero (fun i _ => hf i.val i.property))).trans (add_zero _)
  rw [cut _ (fun a ha => by rw [off a ha,zero_mul]),cut w off]
  simp only [ye]
  exact best

#print axioms Walk.backwards
#print axioms from_frames
end
end Thin
