import M5OCharge
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

variable {Y : Type} {C : chooser n T K N} {R : External Y n T K W}
    {D u : Team n} {A : Board n} {x : Page n K} {y : Y}

theorem fail_le (hk : 0<K) (j t : ℕ) : fail C R H D u A j t x y ≤ 1 := by
  induction j generalizing t x y with
  | zero => rw [fail];unfold mark;split <;>simp
  | succ j ih =>
    rw [fail]
    split
    next h =>
      have l := (C t x.I h.1).property.1
      have r := iid_prob (uniform_prob hk) (samples W T)
      apply le_trans (E_mono l (g:=fun _ => 1) _)
      · rw [E_const l]
      intro g
      apply le_trans (E_mono r (g:=fun _ => 1) (fun _ => ih _))
      rw [E_const r]
    next => unfold mark;split <;>simp

def rate (n K : ℕ) (W : ℝ) := stepLoss n K W + 1/n

theorem cascade (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (hk : 0<K)
    (op : Staged n T K) (ha : ∀ c,A c∈Set.Icc (0:ℚ) 1) (j : ℕ) (ht : t≤T) :
    fail C R H D u A j t x y ≤ credit T t W H D u (grid T A) x + j*rate n K W := by
  have nn : 0 ≤ rate n K W := add_nonneg (delta n K hw) (by positivity)
  have wp : 0 < W := by linarith
  induction j generalizing t x y with
  | zero =>
    rw [fail,Nat.cast_zero,zero_mul,add_zero]
    exact tip hw hh hu hp hk ht ha
  | succ j ih =>
    by_cases small : credit T t W H D u (grid T A) x < 1
    swap
    · exact (fail_le hk _ _).trans ((le_of_not_gt small).trans
        (le_add_of_nonneg_right (by positivity)))
    rw [fail]
    split
    swap
    · exact (tip hw hh hu hp hk ht ha).trans (le_add_of_nonneg_right (by positivity))
    rename_i e
    have good := e.1.1
    unfold credit at small
    split at small
    swap
    · exact (lt_irrefl _ small).elim
    rename_i h
    have v := (min_lt_iff.mp small).resolve_left (lt_irrefl _)
    have cheap := (le_add_of_nonneg_left (healthy_nn h.seen.weight)).trans_lt v
    let μ := (C t x.I e.1).val
    have l : Prob μ := (C t x.I e.1).property.1
    have r := iid_prob (uniform_prob hk) (samples W T)
    let a := grid T A
    let p (g : Ticket T K t N x.I) :=
      risk t x.I (tool g) a + fee W H T t D (board a) x + price W + j*rate n K W
    apply le_trans (b:=E μ p)
    · apply E_mono l
      intro g
      let z := R.extend y t x (tool g)
      let m := tuple (samples W T) (uniform K)
      let X (b : Draw T K W) := plus D t x (tool g) b a (z b).2
      apply le_trans (b:=E m (fun b => credit T (t+1) W H D u a (X b) + j*rate n K W))
      · exact E_mono r fun b => ih (x:=X b) (y:=(z b).1) good
      rw [E_add,E_const r]
      exact add_le_add (charge hw hh hu hp hk good op h cheap _ (fun b => (z b).2)) le_rfl
    · unfold p
      simp only [E_add,E_const l,credit,if_pos h,min_eq_right v.le,Nat.cast_succ]
      have bound := (C t x.I e.1).property.2 a
      change E μ _ ≤ _ at bound
      unfold rate stepLoss
      unfold a at *
      linarith

#print axioms cascade
end OpenRule
end
end Review.Scan

