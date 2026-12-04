import Endpoint14.Delayed
import Endpoint14.PhysicalValues
import Endpoint14.ReplayPhase

/-! Compile one physical query of the publicly laid-out calibrated matrix
into one logical core query. On public blocks the reply ignores the core
value. Thus repetitions and copies of a phase can be decoded in their
original positions without communicating within a batch. -/
namespace Endpoint14.PhysicalReplay

open AddressBridge PrefixCount TreeWeights WordFamily Phase PhysicalTree
open Paper01.Adaptive ReplayPhase

abbrev LayoutCell (a k R m g : ℕ) :=
  ((Option (Address a (2^a*(k+1)) R) ⊕ Fin g) × Bool) ×
    ((ColumnsFor a (Word (k+1) m) ⊕ Fin g) × Bool)

def probe {a k R m g : ℕ} (q : LayoutCell a k R m g) : Slot a k m R :=
  match q.1.1, q.2.1 with
  | .inl (some row), .inl col => (row,col)
  | _, _ => (.inl (root a), .inr (.inl 0))

def decode {a k R m g : ℕ} (q : LayoutCell a k R m g) (x : ℚ) : ℚ :=
  let e : Entry := match q.1.1, q.2.1 with
    | .inl (some _), .inl _ => signedQ x
    | .inr i, .inr j => if i = j then .pos else .zero
    | _, _ => .zero
  bit e q.1.2 q.2.2

theorem probe_correct {a k R m g : ℕ} (w : World a k R m) (b : Bool)
    (q : LayoutCell a k R m g) :
    decode q (actual w b (probe q)) = physical w b g q.1 q.2 := by
  rcases q with ⟨⟨(u | i),r⟩,⟨(v | j),c⟩⟩
  · cases u <;> rfl
  · cases u <;> rfl
  · rfl
  · rfl

variable {a k R m g : ℕ} {P : Type}

def code (layout : P → LayoutCell a k R m g) : BatchCode P ℚ (Slot a k m R) ℚ where
  send qs := qs.map (fun p => probe (layout p))
  read qs ans := qs.zipWith (fun p z => (p,decode (layout p) z.2)) ans

theorem faithful (layout : P → LayoutCell a k R m g) (w : World a k R m) (b : Bool) :
    (code layout).Faithful (fun q => physical w b g (layout q).1 (layout q).2) (actual w b) := by
  intro qs
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    change (p, decode (layout p) (actual w b (probe (layout p)))) :: _ = _ :: _
    rw [probe_correct]
    exact congrArg (List.cons _) ih

theorem exact (layout : P → LayoutCell a k R m g) (w : World a k R m) (b : Bool)
    (ask : Rule P ℚ) (rounds : ℕ) :
    let real := fun q => physical w b g (layout q).1 (layout q).2
    let logical := run ((code layout).compile ask) (fun _ => actual w b) rounds
    (code layout).replay ask logical = run ask (fun _ => real) rounds ∧
      queryCount logical = queryCount (run ask (fun _ => real) rounds) := by
  exact ⟨(code layout).exact_replay ask _ _ (faithful layout w b) rounds,
    by simpa only [one_mul] using (code layout).exact_cost ask _ _ (faithful layout w b) 1
        (fun qs => by simp [code]) rounds⟩

end Endpoint14.PhysicalReplay
