import Batch2Observe
import Batch2Fibre
import Batch2Reward

/-! All fields of a public Bayesian session from an arbitrary input prior. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch Clock
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T : ℕ} [NeZero n] [NeZero T] [Fintype G]
variable {v : Table G n T} {p : G → ℝ}
variable (A : G → Board n) (B K : ℕ)

def side (s : Bool) : Trace (World p v) (Fin n) where
  X w := (benchmark A s (input w) (route A B K w)).val
  w w := (winner (A (input w)) (route A B K w) s).w
  v t w := vec (A (input w)) (route A B K w) s t
  Z := Run.Z A B K s
  O := announced A B K (!s)

omit [NeZero T] in
theorem show_mark (s : Bool) (t : ℕ) :
    Known (history (p:=p) (v:=v) A B K (t+1)) (announced A B K s t) := by
  intro w w' e
  have h := step_known (view_iff.mp e).1 (Nat.lt_succ_self _)
  unfold announced mark
  rw [h]

omit [NeZero T] in
theorem charges (w : World p v) (t : ℕ) :
    let d := delays A B K w t
    let f := announced A B K false t w
    let g := announced A B K true t w
    d ≤ 1 ∧ 1-f ≤ d ∧ 1-g ≤ d ∧ (d:ℝ) ≤ (1-g)+(1-f) := by
  dsimp only [delays,announced,charge,mark,pick,shown]
  cases row : (step (route A B K w) t).1.2 <;> cases col : (step (route A B K w) t).2.2 <;>
    norm_num [row,col]

theorem hidden_mask (s : Bool) (t : ℕ) :
    Known (history (p:=p) (v:=v) A B K (t+1))
      (mask (side A B K s).O (side A B K s).v t) := by
  intro w w' e
  dsimp only [mask,side]
  rw [← show_mark A B K (!s) t w w' e]
  split
  · rename_i h
    apply vec_known e (Nat.lt_succ_self _)
    right
    change (mark A B K (!s) t w).2 = false
    unfold announced shown at h
    split at h
    · norm_num at h
    · exact Bool.eq_false_iff.mpr (by assumption)
  · rfl

theorem all_visible (s : Bool) (b : ℕ) (w w' : World p v)
    (h : history A B K (start T B K (delays A B K w) (b+1)) w =
      history A B K (start T B K (delays A B K w) (b+1)) w') :
    ∀ j < start T B K (delays A B K w) (b+1),
      (side A B K s).v j w = (side A B K s).v j w' := by
  intro j hj
  apply vec_known h hj
  exact Or.inl (by change j < cut B K (begin B K (route A B K w) (b+1)) (route A B K w)
                   rw [cut_begin];exact hj)

theorem optimum (s : Bool) (w : World p v) (q : Fin n → ℝ) (hq : Prob q) :
    ∃ t < T, E q ((side A B K s).v t w) ≤ (side A B K s).w w := by
  obtain ⟨i,e⟩ := (winner (A (input w)) (route A B K w) s).opt hq
  exact ⟨i.val,i.isLt,e⟩

variable (hp : Prob p) (hv : ∀ k, Prob (v k))
variable (bounds : ∀ a c, A a c ∈ Set.Icc (0:ℚ) 1)
variable (h : fitsTable p A B K (benchmark A) v)

include hp hv bounds h in
theorem strategy (s : Bool) :
    Play (μ p v) (history A B K) T B K (delays A B K)
      (side A B K s) (side A B K (!s)) := by
  constructor
  · exact fun w => (benchmark A s (input w) (route A B K w)).property
  · intro w
    exact (winner (A (input w)) (route A B K w) s).bounded
      (fun t i => vec_unit (bounds _) _ _ _ i)
  · exact fun _ _ _ => vec_unit (bounds _) _ _ _ _
  · exact fun t ht w => (winner (A (input w)) (route A B K w) s).low ⟨t,ht⟩
  · exact fun t ht => projection A B K t hp hv h s ht
  · intro t w
    change shown (mark A B K (!s) t w) = 0 ∨ shown (mark A B K (!s) t w) = 1
    unfold shown;split <;> simp
  · exact fun t _ => show_mark A B K (!s) t
  · exact fun t _ => hidden_mask A B K s t
  · intro w t
    have z := charges A B K w t
    cases s
    · exact z.2.2.1
    · exact z.2.1
  · exact chance A B K (!s) hp hv
  · exact all_visible A B K s

def game (hp : Prob p) (hv : ∀ k, Prob (v k)) :
    Game (μ p v) (history A B K) T (side A B K false) (side A B K true) where
  A w := realGame (A (input w))
  row := label A B K false
  col := label A B K true
  rows := labels A B K false hp hv (fun a => realGame (A a))
  cols := labels A B K true hp hv (fun a => realGame (A a))
  first := fun _ _ _ _ => rfl
  second := fun _ _ _ _ => rfl

def session (hp : Prob p) (hv : ∀ k, Prob (v k))
    (bounds : ∀ a c, A a c ∈ Set.Icc (0:ℚ) 1) (h : fitsTable p A B K (benchmark A) v) :
    Session (μ p v) (history A B K) T B K (delays A B K)
      (side A B K false) (side A B K true) where
  prob := support_prob hp hv
  full w := w.property
  pub := world_public A B K
  bit w t := (charges A B K w t).1
  join w t := (charges A B K w t).2.2.2
  s := strategy A B K hp hv bounds h false
  r := strategy A B K hp hv bounds h true
  game := game A B K hp hv
  maxS := optimum A B K false
  maxR := optimum A B K true

#print axioms hidden_mask
#print axioms strategy
#print axioms session
end
end Batch2.Run

