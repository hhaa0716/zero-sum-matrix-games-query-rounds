import M5Rule

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable [NeZero n]
def stop (P : Policy n J K) (T N : ℕ) (W H : ℝ) (D u : Team n)
    (a : Grid n J) (out : ℕ × Page n K) :=
  out.1 ≤ T ∧ (out.1=T ∨ N < out.2.I.S.card) ∧ Pass P T N W H D u out.1 a out.2

def rounds (P : Policy n J K) := 4096+(1+P.batches)
def per (P : Policy n J K) (T N : ℕ) (W : ℝ) (D : Team n) :=
  stageCost n T K N + (samples W T*(D.card:ℝ)+P.budget)
def stepLoss (n K : ℕ) (W : ℝ) := stageRisk n K+price W

variable {P : Policy n J K} {D u : Team n} {a : Grid n J} {x : Page n K}

theorem debt_nn (hw : 1<W) (hh : 0<H) : 0 ≤ debt P T N W H D u t a x := by
  unfold debt
  split
  · rename_i h
    exact le_min zero_le_one (add_nonneg (healthy_nn h.hist.seen.weight)
      (energy_nn (by linarith) hh _ _ _ _))
  · exact zero_le_one

theorem delta (n K : ℕ) (hw : 1<W) : 0 ≤ stepLoss n K W := by
  have : 0<W := by linarith
  unfold stepLoss stageRisk price;positivity

theorem run (P : Policy n J K) (N : ℕ) (D : Team n) (hw : 1<W) (hh : 0<H)
    (hu : H≤W^8) (hp : 0<T) (hj : 0<J) (hk : 0<K) (op : Staged n T K)
    (base : ∀ b,(b,0) ∈ u) (k t : ℕ) (ht : t+k=T) (x : Page n K) :
    RunAt (k*rounds P) (k*per P T N W D)
      (fun a => debt P T N W H D u t a x + k*stepLoss n K W)
      (fun a y => if stop P T N W H D u a y then 0 else 1) := by
  have pp : 0 ≤ per P T N W D := by
    have := P.nn
    unfold per stageCost;positivity
  have dn := delta n K hw
  induction k generalizing t x with
  | zero =>
    apply RunAt.pure (t,x) (by positivity)
    intro a
    split
    · exact add_nonneg (debt_nn hw hh) (by positivity)
    · rename_i h
      have bad : ¬Pass P T N W H D u t a x := fun g => h ⟨by dsimp;omega,Or.inl ht,g⟩
      simp only [debt,if_neg bad,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ k ih =>
    by_cases yes : Ok N x.I
    swap
    · apply RunAt.pure (t,x) (by positivity)
      intro a
      split
      · exact add_nonneg (debt_nn hw hh) (by positivity)
      · rename_i h
        have bad : ¬Pass P T N W H D u t a x := by
          intro g
          apply h
          refine ⟨by dsimp;omega,Or.inr (lt_of_not_ge ?_),g⟩
          exact fun fit => yes ⟨g.hist.seen.weight,fun b => g.hist.keep (base b),fit⟩
        rw [debt,if_neg bad]
        exact le_add_of_nonneg_right (by positivity)
    have e := play_engine P W H D u hw hh (by omega : t<T) hj op x yes
    let d := stepLoss n K W
    rw [Nat.succ_mul,Nat.add_comm, Nat.cast_succ,
      show (k+1:ℝ)*per P T N W D = stageCost n T K N +
        (samples W T*(D.card:ℝ)+P.budget+k*per P T N W D) by unfold per;ring]
    unfold rounds
    rw [Nat.add_assoc 4096 (1+P.batches) _]
    apply ((e.add (price W + k*d)).mono
      (p':=fun a => debt P T N W H D u t a x+(k+1:ℝ)*stepLoss n K W)
      (fun a => le_of_eq (by unfold d stepLoss;ring)) (g:=_) (fun _ _ => le_refl _)).bind
    intro y
    have b := batch (D:=D) (u:=u) P hw hh hu hp hj hk (by omega : t<T) op yes.2.2 y
    have eq (a) : pause P T N W H D u t x a y + (price W + k*d) =
        pause P T N W H D u t x a y + price W + k*d := by ring
    simp only [eq]
    apply (b.add (k*d)).bind
    intro y'
    exact ih (t+1) (by omega) y'

#print axioms run
end
end Review.Scan
