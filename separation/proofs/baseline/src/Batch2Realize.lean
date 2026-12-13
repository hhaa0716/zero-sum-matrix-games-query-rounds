import Batch2Decode
import Batch2Compiler
import Batch2Minimax

/-! Interface to a simulator. Correctness needs only the joint law and an
equality of the raw decoded state along paths completed before the cutoff.
No loss or success probability bound is required of a simulator. -/
namespace Batch2
open Finset Clock BinaryReduction.FrontTwoBatch Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n T B K : ℕ} {U : ℝ} {G S M : Type} [Fintype G]

abbrev Answer (n : ℕ) := State (Fin n) (Fin n)
abbrev Solver (n B : ℕ) (S M : Type) := Machine n B S M (Answer n)
def realGame (A : Board n) (i j : Fin n) : ℝ := A (i,j)
def cap (T B : ℕ) := 32*⌈(T:ℝ)/B⌉₊

def valid (ε : ℝ) (A : Board n) (b : Answer n) :=
  sound (realGame A) b ∧ width b ≤ ε
def loss (ε : ℝ) (A : Board n) (b : Answer n) : ℝ :=
  if valid ε A b then 0 else 1

variable [NeZero T] [NeZero n]

def solve {Ω H : Type} [Fintype Ω] {μ : Ω → ℝ} {F : ℕ → Ω → H}
    {d : Ω → ℕ → ℕ} {L R : Trace Ω (Fin n)} (a : Session μ F T B K d L R) (x : Ω) :=
  Batch2.decode (fun t : Fin T => a.game.row t x) (fun t : Fin T => a.game.col t x)
    (fun t : Fin T => L.v t x) (fun t : Fin T => R.v t x)

theorem solved {Ω H : Type} [Fintype Ω] {μ : Ω → ℝ} {F : ℕ → Ω → H}
    {d : Ω → ℕ → ℕ} {L R : Trace Ω (Fin n)} (a : Session μ F T B K d L R) (x : Ω) :
    sound (a.game.A x) (solve a x) ∧ width (solve a x) ≤ gap L R x := by
  refine ⟨decode_sound _ (fun t => a.game.first t t.isLt x)
    (fun t => a.game.second t t.isLt x),?_⟩
  let s := restricted (fun t : Fin T => L.v t x)
  let r := restricted (fun t : Fin T => R.v t x)
  obtain ⟨i,hi,ei⟩ := a.maxS x s.p.val s.p.property
  obtain ⟨j,hj,ej⟩ := a.maxR x r.p.val r.p.property
  have f : s.w ≤ L.w x := (s.low ⟨i,hi⟩).trans ei
  have g : r.w ≤ R.w x := (r.low ⟨j,hj⟩).trans ej
  change s.w - (1-r.w) ≤ L.w x + R.w x - 1
  linarith

structure Simulator (S M : Type) (A : G → Board n) (p : G → ℝ) (T B K : ℕ)
    [NeZero T] [NeZero n] where
  Ω : Type
  H : Type
  D : Type
  [fo : Fintype Ω]
  [fd : Fintype D]
  μ : Ω → ℝ
  F : ℕ → Ω → H
  d : Ω → ℕ → ℕ
  left : Trace Ω (Fin n)
  right : Trace Ω (Fin n)
  play : Session μ F T B K d left right
  input : Ω → G
  tape : Ω → D
  q : D → ℝ
  prob : Prob q
  law : ∀ f : G → D → ℝ, E μ (fun x => f (input x) (tape x)) = E p (fun g => E q (f g))
  board : ∀ x, play.game.A x = realGame (A (input x))
  program : D → Solver n B S M
  matchPath : ∀ x, used T B K (d x) ≤ cap T B →
    (program (tape x)).result (cap T B) (A (input x)) = solve play x

attribute [instance] Simulator.fo Simulator.fd

theorem simulator_loss {A : G → Board n} {p : G → ℝ} (a : Simulator S M A p T B K)
    (h : Parameters n T B K U) :
    E p (fun g => E a.q (fun u => loss (32768*(U/T)) (A g)
      ((a.program u).result (cap T B) (A g)))) ≤ 1/8 := by
  obtain ⟨nn,eg,ec⟩ := performance a.play (U:=U) (by simpa using h)
  let v := U/T
  let b := (T:ℝ)/B
  have hu := h.u
  have ht := h.t
  have hb := h.b
  have hv : 0 < v := by unfold v;positivity
  have hb' : 0 < b := by unfold b;positivity
  let r := (32768*v)⁻¹
  let s := (32*b)⁻¹
  have hr : 0 ≤ r := by unfold r;positivity
  have hs : 0 ≤ s := by unfold s;positivity
  have rg : r*(32768*v) = 1 := inv_mul_cancel₀ (by positivity)
  have sb : s*(32*b) = 1 := inv_mul_cancel₀ (by positivity)
  let g := gap a.left a.right
  let c := fun x => used T B K (a.d x)
  let f := fun i u => loss (32768*v) (A i) ((a.program u).result (cap T B) (A i))
  have point (x : a.Ω) : f (a.input x) (a.tape x) ≤ r*g x + s*c x := by
    have c0 : 0 ≤ c x := sum_nonneg (fun _ _ => ite_nonneg (by norm_num) le_rfl)
    have gp : 0 ≤ r*g x := mul_nonneg hr (nn x)
    have cp := mul_nonneg hs c0
    have le : f (a.input x) (a.tape x) ≤ 1 := by unfold f loss;split <;> norm_num
    by_cases ge : g x ≤ 32768*v
    · by_cases ce : c x ≤ 32*b
      · have cap' : c x ≤ cap T B := by
          unfold cap
          push_cast
          exact ce.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil b) (by norm_num))
        have o := solved a.play x
        rw [a.board x] at o
        unfold f loss
        rw [a.matchPath x cap',if_pos (show valid (32768*v) (A (a.input x)) (solve a.play x)
          from ⟨o.1,o.2.trans ge⟩)]
        exact add_nonneg gp cp
      · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ce) hs]
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ge) hr]
  change E p (fun i => E a.q (f i)) ≤ _
  rw [← a.law f]
  apply (E_mono a.play.prob point).trans
  rw [E_add,E_mul,E_mul]
  have ge : E a.μ g ≤ 1940*v := by unfold v;rw [← mul_div_assoc];exact eg
  have ce : E a.μ c ≤ 2*b := ec
  linarith [mul_le_mul_of_nonneg_left ge hr,mul_le_mul_of_nonneg_left ce hs]

#print axioms solved
#print axioms simulator_loss
end
end Batch2

