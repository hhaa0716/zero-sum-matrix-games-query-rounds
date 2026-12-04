import AdaptiveTranscript
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Deterministic block search for a word from prefix-match tests carried by
whole-column replies. The alphabet, word length and block width are public.
No unqueried answer is used to select a word. -/
namespace Paper01.TightPrefixSearch
open Adaptive
noncomputable section
open scoped Classical

abbrev Word (L m : ℕ) := Fin L → Fin m
def Agrees {L m : ℕ} (d : ℕ) (v secret : Word L m) : Prop :=
  ∀ i, i.val < d → v i = secret i

variable {L m : ℕ} {A : Type*} [NeZero m]

def extend (k d : ℕ) (v : Word L m) (u : Fin k → Fin m) : Word L m :=
  fun i => if i.val < d then v i else if h : i.val - d < k then u ⟨i.val-d,h⟩ else 0

def candidates (k d : ℕ) (v : Word L m) : List (Word L m) :=
  (Finset.univ : Finset (Fin k → Fin m)).toList.map (extend k d v)

theorem candidates_length (k d : ℕ) (v : Word L m) :
    (candidates k d v).length = m^k := by
  classical
  simp [candidates]

private theorem has_extension {d : ℕ} (k : ℕ) {v secret : Word L m}
    (ok : Agrees d v secret) :
    ∃ w ∈ candidates k d v, Agrees (d+k) w secret := by
  let u : Fin k → Fin m := fun j => if h : d+j.val < L then secret ⟨d+j.val,h⟩ else 0
  refine ⟨extend k d v u, ?_, ?_⟩
  · simp [candidates]
  · intro i hi
    by_cases old : i.val < d
    · simpa [extend,old] using ok i old
    · have bound : i.val-d<k := by omega
      have back : d+(i.val-d)=i.val := by omega
      simp [extend,old,bound,u,back]

def chosen (test : ℕ → Word L m → A → Prop) (d : ℕ)
    (hist : Transcript (Word L m) A) : Word L m :=
  match hist with
  | [] => fun _ => 0
  | b :: _ => if h : ∃ r : Word L m × A, r ∈ b ∧ test d r.1 r.2
    then h.choose.1 else fun _ => 0

def rule (k : ℕ) (test : ℕ → Word L m → A → Prop) : Rule (Word L m) A :=
  fun t hist => candidates k (t*k) (chosen test (t*k) hist)

theorem rule_cost (k t : ℕ) (test : ℕ → Word L m → A → Prop)
    (hist : Transcript (Word L m) A) : (rule k test t hist).length = m^k :=
  candidates_length _ _ _

theorem invariant (k : ℕ) (test : ℕ → Word L m → A → Prop)
    (read : Word L m → A) (secret : Word L m)
    (accurate : ∀ d w, test d w (read w) ↔ Agrees d w secret) (t : ℕ) :
    Agrees (t*k) (chosen test (t*k) (run (rule k test) (fun _ => read) t)) secret := by
  induction t with
  | zero => simp [Agrees]
  | succ t ih =>
    let hist := run (rule k test) (fun _ => read) t
    let q := rule k test t hist
    let b := q.map (fun w => (w,read w))
    obtain ⟨w,mem,ok⟩ := has_extension k ih
    have witness : ∃ r : Word L m × A, r ∈ b ∧ test ((t+1)*k) r.1 r.2 := by
      refine ⟨(w,read w),List.mem_map.mpr ⟨w,mem,rfl⟩,?_⟩
      apply (accurate _ _).2
      simpa [Nat.succ_mul] using ok
    change Agrees ((t+1)*k) (chosen test ((t+1)*k) (b::hist)) secret
    rw [chosen, dif_pos witness]
    obtain ⟨w',_,eq⟩ := List.mem_map.mp witness.choose_spec.1
    have sound := witness.choose_spec.2
    rw [← eq] at sound ⊢
    exact (accurate _ _).1 sound

theorem recover {k t : ℕ} (ht : L ≤ t*k) (test : ℕ → Word L m → A → Prop)
    (read : Word L m → A) (secret : Word L m)
    (accurate : ∀ d w, test d w (read w) ↔ Agrees d w secret) :
    chosen test (t*k) (run (rule k test) (fun _ => read) t) = secret := by
  funext i
  exact invariant k test read secret accurate t i (lt_of_lt_of_le i.isLt ht)

#print axioms recover
end
end Paper01.TightPrefixSearch
