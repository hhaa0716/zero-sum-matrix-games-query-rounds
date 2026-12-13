import Q5Boundary
import Q5Fresh

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

variable {D ℓ l j a : ℕ} {f w z x y H : ℝ} 
namespace Timed

variable (s : Tuning T)

def fixed (D : ℕ) (f : ℝ) :=
  s.low + 2*s.P*shrink s.L + s.c*s.m + 1024*s.c*D^2*f

def variableCost (D : ℕ) (f : ℝ) := 64/(s.m:ℝ) + 2*D*shrink f

def wave (D k l t : ℕ) := (1+l) + if (t+1)%D=0 then k else 0

theorem multi (hJ : 0<J) (hK : 0<K) (ht : t<T) (hd : 0<D)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (i : Label n) (v : Slot t (t%D))
    (S : Grid n J → Prop) (w : Grid n J → ℝ) (ww : ∀ b,0≤w b) (z z' : ℝ)
    (pay : ∀ b,S b → ∀ j≤t,center (board b) (F j) = Z j)
    (safe : ∀ b,S b → v.kept=true → dev (board b) (F t) i ≤ z'-z)
    (pos : ∀ b,S b → 0≤z') (low : s.b≤f) (cap : f≤s.L)
    (rare : 12*shrink s.b ≤ s.d)
    (long : RoundBudget.star s.L+1 < RoundBudget.star s.b + k)
    (short : RoundBudget.star s.L + 1 < RoundBudget.star f + l) :
    On S (wave D k l t) s.c (fun b => billed s D (board b) F i v (w b) z +
      (fixed s D f + w b * variableCost s D f))
      (fun b (y : Later v ((t+1)%D)) => billed s D (board b) F i y.val (w b) z') := by
  have first : On S (1+l) s.c (fun b => billed s D (board b) F i v (w b) z +
      (s.drift (w b) + shortCost s D f (w b)))
      (fun b (y : Later v (t%D+1)) => billed s D (board b) F i y.val (w b) z') := by
    cases v with
    | ready u =>
      exact ready_step s hJ hK D l F Z i u S w ww z z' pay safe (s.bl.le.trans low)
    | wait u =>
      exact wait_step s hJ hK (Nat.mod_lt t hd) F Z i u S w ww z z' pay pos low cap short
  have start : On S (1+l) s.c (fun b => billed s D (board b) F i v (w b) z +
      (fixed s D f + w b * variableCost s D f))
      (fun b (y : Later v (t%D+1)) =>
        billed s D (board b) F i y.val (w b) z' + s.P*shrink s.L) := by
    apply first.convert id
    intro b _ y
    simp only [id_eq,fixed,variableCost,Tuning.drift,shortCost]
    exact le_of_eq (by ring)
  unfold wave
  apply start.bind
  intro x
  have next := boundary s hJ hK ht hd F Z i x.val S w ww z' pay pos rare long
  apply next.convert (fun y => ⟨y.val,fun h => y.property (x.property h)⟩)
  exact fun _ _ _ => le_rfl

#print axioms multi
end Timed
end
end Review

