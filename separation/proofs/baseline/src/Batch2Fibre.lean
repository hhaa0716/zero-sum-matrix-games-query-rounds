import Batch2Tree
import Batch2World

/-! Common likelihood on the compatibility class and the exact posterior. -/
namespace Batch2.Run
open Finset Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T : ℕ} [NeZero n] [Fintype G]
variable {v : Table G n T} {p : G → ℝ}
variable (A : G → Board n) (B K t : ℕ) (h : Hist G n T)

def possible (d : Tape G n T) : ℝ :=
  if ∃ a, addr A B K t a (path A B K a d) = h then 1 else 0

omit [Fintype G] in
theorem identical (ht : t ≤ T) (a : G) (d : Tape G n T) :
    addr A B K t a (path A B K a d) = h ↔
      a ∈ h.2.2 ∧ ∃ c, addr A B K t c (path A B K c d) = h := by
  constructor
  · intro e
    exact ⟨by rw [← e]; exact self_mem _ _ _ _ _ _,a,e⟩
  · rintro ⟨ha,c,hc⟩
    rw [← hc] at ha ⊢
    exact (addr_iff.mpr (coupled A B K c d ht ha)).symm

theorem likelihood (ht : t ≤ T) (s : Bool) (Y : G → ℝ) :
    E p (fun a => E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
      then Y a else 0)) =
    ∑ a, restrict p (C (s,h)) a * E (draw v) (possible A B K t h) * Y a := by
  apply sum_congr rfl
  intro a _
  have e (d : Tape G n T) : (if addr A B K t a (path A B K a d) = h then Y a else 0)
      = (if a ∈ h.2.2 then Y a else 0) * possible A B K t h d := by
    rw [if_congr (identical A B K t h ht a d) rfl rfl]
    unfold possible
    split_ifs <;> simp_all
  simp only [e,E_mul,restrict,C,decide_eq_true_eq]
  by_cases ha : a ∈ h.2.2 <;> simp only [ha,if_false,if_true] <;> ring

def fitsTable (p : G → ℝ) (A : G → Board n) (B K : ℕ) (X : Comparator G n T)
    (v : Table G n T) :=
  ∀ k i (c : ℝ), (∑ a, restrict p (C k) a * c * (forest A B K X k a).run v i)
    = ∑ a, restrict p (C k) a * c * v k i

theorem policy (hp : Prob p) (X : Comparator G n T) :
    ∃ v : Table G n T, (∀ k, Prob (v k)) ∧ fitsTable p A B K X v :=
  posterior_table (forest A B K X) hp C

theorem joint_law (hp : Prob p) (hv : ∀ k, Prob (v k)) (f : G → Tape G n T → ℝ) :
    (∑ w : World p v, if keyAt A B K t w = h then μ p v w * f (input w) (tape w) else 0) =
    E p (fun a => E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
      then f a d else 0)) := by
  rw [← integral hp hv (fun a d => if addr A B K t a (path A B K a d) = h then f a d else 0)]
  apply sum_congr rfl
  intro w _
  dsimp only
  by_cases e : keyAt A B K t w = h
  · have q : addr A B K t (input w) (path A B K (input w) (tape w)) = h := e
    rw [if_pos e,if_pos q]
  · have q : addr A B K t (input w) (path A B K (input w) (tape w)) ≠ h := e
    rw [if_neg e,if_neg q,mul_zero]

theorem projection (hp : Prob p) (hv : ∀ k, Prob (v k)) {X : Comparator G n T}
    (eq : fitsTable p A B K X v) (s : Bool) (ht : t ≤ T) :
    Post (μ p v) (fun w => (X s (input w) (route A B K w)).val)
      (history A B K t) (Z A B K s t) := by
  have pr : Post (μ p v) (fun w => (X s (input w) (route A B K w)).val)
      (keyAt A B K t) (Z A B K s t) := by
    apply of_fibres (fun _ => hv _) (fun _ _ e => congrArg (fun h => v (s,h)) e)
    intro h i
    let Y := fun a => (forest A B K X (s,h) a).run v i
    calc
      _ = E p (fun a => E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
          then (X s a (path A B K a d)).val i else 0)) :=
        joint_law A B K t h hp hv (fun a d => (X s a (path A B K a d)).val i)
      _ = E p (fun a => E (draw v) (fun d => if addr A B K t a (path A B K a d) = h
          then Y a else 0)) :=
        congrArg (E p) (funext fun a => continuation_law hv A B K X s a i ht h)
      _ = _ := by
        rw [likelihood A B K t h ht s Y]
        unfold Y
        rw [eq (s,h) i,← likelihood A B K t h ht s (fun _ => v (s,h) i),
          ← joint_law A B K t h hp hv (fun _ _ => v (s,h) i)]
        apply sum_congr rfl
        intro w _
        by_cases e : keyAt A B K t w = h <;> simp only [e,if_true,if_false]
  exact ⟨pr.prob,fun _ _ e => pr.known _ _ ((history_iff _ _ _).mp e),
    fun i g hg => pr.project i g (fun _ _ e => hg _ _ ((history_iff _ _ _).mpr e))⟩

#print axioms identical
#print axioms policy
#print axioms projection
end
end Batch2.Run

