import Batch2World
import Batch2Pair

/-! Conditional action law in the public filtration, including the
opposite-side delay probabilities needed in the stopped analysis. -/
namespace Batch2.Run
open Lot BinaryReduction.FrontTwoBatch Clock
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T t : ℕ} [NeZero n] [Fintype G]
variable {v : Table G n T} {p : G → ℝ}

def mark (A : G → Board n) (B K : ℕ) (s : Bool) (t : ℕ) (w : World p v) :=
  pick s (step (route A B K w) t)
def label (A : G → Board n) (B K : ℕ) (s : Bool) (t : ℕ) (w : World p v) :=
  (mark A B K s t w).1
def announced (A : G → Board n) (B K : ℕ) (s : Bool) (t : ℕ) (w : World p v) :=
  shown (mark A B K s t w)

theorem factor {D H U : Type} [Inhabited U] {F : D → H} {f : D → U} (h : Known F f) :
    ∃ g : H → U, ∀ d, f d = g (F d) := by
  let g (k : H) := if e : ∃ d, F d = k then f e.choose else default
  refine ⟨g,?_⟩
  intro d
  have e : ∃ y, F y = F d := ⟨d,rfl⟩
  simpa only [g,dif_pos e] using (h _ _ e.choose_spec).symm

variable (A : G → Board n) (B K : ℕ) (s : Bool)
variable (hp : Prob p) (hv : ∀ h, Prob (v h))
include hv

theorem mark_input (a : G) (ht : t < T) (f : View G n T → Action n → ℝ) :
    E (draw v) (fun d => f (view A B K t a (path A B K a d))
      (pick s (step (path A B K a d) t))) =
    E (draw v) (fun d =>
      let x := path A B K a d
      E (flagged (v (s,addr A B K (cut B K t x) a x)) (v (s,addr A B K t a x)))
        (f (view A B K t a x))) := by
  let g := fun x : Raw n T => fun m => f (view A B K t a x) (pick s m)
  have e (d : Tape G n T) :
      view A B K t a (roll A B K a d t) = view A B K t a (path A B K a d) :=
    view_iff.mpr ⟨(roll_fixed _ _ _ _ _ _).trans (path_trim _ _ _ _ _ ht.le).symm,
      self_mem _ _ _ _ _ _⟩
  apply Eq.trans _ ((refresh hv A B K a ht g).trans _)
  · apply congrArg (E (draw v))
    funext d
    unfold g
    rw [e d]
  apply congrArg (E (draw v))
  funext d
  apply (mark_law hv A B K t a (roll A B K a d t) s (f (view A B K t a (roll A B K a d t)))).trans
  rw [e d,same_addr (e d),addr_iff.mpr (e d)]

include hp

theorem mark_event (ht : t < T) (f : World p v → Action n → ℝ)
    (known : ∀ w w', input w = input w' → history A B K t w = history A B K t w' → f w = f w') :
    E (μ p v) (fun w => f w (mark A B K s t w)) =
    E (μ p v) (fun w => E (flagged (Z A B K s (cut B K t (route A B K w)) w)
      (Z A B K s t w)) (f w)) := by
  have hk : Known (fun w => (input w,history A B K t w)) f :=
    fun _ _ e => known _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2
  obtain ⟨g,hg⟩ := factor hk
  let L := fun a (d : Tape G n T) => g (a,view A B K t a (path A B K a d))
    (pick s (step (path A B K a d) t))
  let R := fun a (d : Tape G n T) =>
    let x := path A B K a d
    E (flagged (v (s,addr A B K (cut B K t x) a x)) (v (s,addr A B K t a x)))
      (g (a,view A B K t a x))
  simp only [hg]
  exact (integral hp hv L).trans ((congrArg (E p)
    (funext fun a => mark_input A B K s hv a ht (fun h => g (a,h)))).trans (integral hp hv R).symm)

theorem labels (M : G → Fin n → Fin n → ℝ) :
    Draws (μ p v) (fun w => M (input w)) (history A B K) T
      (label A B K s) (Z A B K s) := by
  intro t ht f known
  have h : ∀ w w' : World p v, input w = input w' →
      history A B K t w = history A B K t w' → (fun m : Action n => f w m.1) = fun m => f w' m.1 :=
    fun w w' e h => by rw [known w w' (Prod.ext (congrArg M e) h)]
  apply (mark_event A B K s hp hv ht (fun w m => f w m.1) h).trans
  exact congrArg (E (μ p v)) (funext fun w => label_law (hv _) (hv _) (f w))

theorem chance :
    Odds (μ p v) (history A B K) T B K (delays A B K) (announced A B K s) (Z A B K s) := by
  intro b t ht g known support
  have h : ∀ w w' : World p v, input w = input w' →
      history A B K t w = history A B K t w' →
      (fun m : Action n => g w * (1-shown m)) = fun m => g w' * (1-shown m) :=
    fun w w' _ e => by rw [known w w' e]
  apply (mark_event A B K s hp hv ht (fun w m => g w * (1-shown m)) h).trans
  apply congrArg (E (μ p v))
  funext w
  rw [E_mul,flag_law]
  by_cases e : g w = 0
  · rw [e,zero_mul,zero_mul]
  obtain ⟨lo,hi⟩ := support w e
  rw [cut_interval (x:=route A B K w) (B:=B) (K:=K) (b:=b) lo hi]
  rfl

#print axioms mark_event
#print axioms labels
#print axioms chance
end
end Batch2.Run

