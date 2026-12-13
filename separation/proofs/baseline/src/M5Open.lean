import M5Tickets
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

def fits (N : ℕ) (S : Team n) := ∀ b : Bool,(S.filter (fun i => i.1=b)).card ≤ N

omit [NeZero n] in
theorem fits.card {S : Team n} (h : fits N S) : S.card ≤ 2*N := by
  have e : S=(S.filter fun i => i.1=true) ∪ (S.filter fun i => i.1=false) := by
    ext i;cases z : i.1 <;> simp [z]
  rw [e,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h true) (h false))

def eligible (T N t : ℕ) (I : Input n) :=
  t<T ∧ Healthy I.W ∧ (∀ b, (b,0)∈I.S) ∧ fits N I.S

def law (T K N t : ℕ) (I : Input n) :=
  { μ : Ticket T K t N I → ℝ // Prob μ ∧ ∀ a,
    E μ (fun g => risk t I (tool g) a) ≤ Engine.loss I.W + stageRisk n K + 1/n}

def chooser (n T K N : ℕ) [NeZero n] :=
  ∀ (t : ℕ) (I : Input n), eligible T N t I → law T K N t I

def build (h : Staged n T K) (N : ℕ) : chooser n T K N :=
  fun _t I e => ⟨_,(common h e.1 (I:=I) (N:=N) ⟨e.2.1,e.2.2.1,e.2.2.2.card⟩).choose_spec⟩

abbrev Draw (T K : ℕ) (W : ℝ) := Fin (samples W T) → Fin K

structure External (Y : Type) (n T K : ℕ) (W : ℝ) where
  halt : Y → ℕ → Page n K → Bool
  extend : Y → ℕ → Page n K → Model n T K → Draw T K W → Y × Team n

def plus (D : Team n) (t : ℕ) (x : Page n K) (P : Model n T K)
    (b : Draw T K W) (a : Grid n T) (extra : Team n) :=
  append D t x (P.out a) ((read D (P.out a) b).out a) extra

omit [NeZero n] in
theorem bills (D : Team n) {I : Input n} (g : Ticket T K t N I)
    (b : Draw T K W) (a : Grid n T) :
    cost (tool g) N ∧
    (paid (read D ((tool g).out a) b (J:=T)).ask a 1 ≤ samples W T * D.card) := by
  refine ⟨g.property.choose_spec.1,?_⟩
  simp only [read,Plan.one,paid,sum_range_one]
  exact visited_card _ D

def credit (T t : ℕ) (W H : ℝ) (D u : Team n) (a : Grid n T) (x : Page n K) :=
  if History T t H D u (board a) x then
    min 1 (Engine.loss x.I.W + fee W H T t D (board a) x) else 1

def passed (T t : ℕ) (W H : ℝ) (D u : Team n) (A : Board n) (x : Page n K) :=
  History T t H D u (board (grid T A)) x ∧
  ((tagged D x).card:ℝ) ≤ H+n/W^2 ∧ ∀ i∈D,∀ j≤t, tally A x.F i 0 j<8

variable {Y : Type}
def fail (C : chooser n T K N) (R : External Y n T K W) (H : ℝ) (D u : Team n)
    (A : Board n) : ℕ → ℕ → Page n K → Y → ℝ
  | 0,t,x,_ => mark (¬passed T t W H D u A x)
  | j+1,t,x,y =>
    if h : eligible T N t x.I ∧ R.halt y t x = false then
      E (C t x.I h.1).val fun g =>
        E (tuple (samples W T) (uniform K)) fun b =>
          let e := R.extend y t x (tool g) b
          fail C R H D u A j (t+1) (plus D t x (tool g) b (grid T A) e.2) e.1
    else mark (¬passed T t W H D u A x)

#print axioms bills
#print axioms build
#print axioms fail
end OpenRule
end
end Review.Scan

