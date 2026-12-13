import R5Hidden

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}

variable {Y X : Type} [Fintype Y] [Fintype X]
def bind (P : Law X) (Q : X → Law Y) : Law Y where
  wt y := P.E (fun x => (Q x).wt y)
  nn y := (Law.const P 0).symm.le.trans (P.mono (fun x => (Q x).nn y))
  norm := by rw [←Law.sumE _ (fun y x => (Q x).wt y)];simp [Law.norm]

theorem bind_E (P : Law X) (Q : X → Law Y) (f : Y → ℝ) :
    (bind P Q).E f = P.E (fun x => (Q x).E f) := by
  unfold bind Law.E
  dsimp only
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def die (n : ℕ) [NeZero n] : Law (Fin n) where
  wt _ := (n:ℝ)⁻¹
  nn _ := by positivity
  norm := by simp [mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)]

def toss (r n : ℕ) [NeZero n] := Law.joint (fun _ : Fin r => die n)

theorem toss_E [NeZero n] (j : Fin r) (f : (Fin r → Fin n) → ℝ) :
    (toss r n).E f =
    (toss r n).E (fun I => (n:ℝ)⁻¹ * ∑ i, f (Function.update I j i)) := by
  have h := Law.fresh (fun _ => die n) j f
  simpa only [die,toss,Law.E,←mul_sum] using h

variable [NeZero n] [NeZero z]
def avg (f : (Fin r → Fin n) → (Fin r → Fin z) → ℝ) :=
  (toss r n).E (fun I => (toss r z).E (f I))

theorem avg_const (x : ℝ) :
    avg (fun (_ : Fin r → Fin n) (_ : Fin r → Fin z) => x) = x := by simp [avg]

theorem avg_add (f g : (Fin r → Fin n) → (Fin r → Fin z) → ℝ) :
    avg (fun I W => f I W + g I W) = avg f + avg g := by simp only [avg,Law.add]

theorem avg_mul (a : ℝ) (f : (Fin r → Fin n) → (Fin r → Fin z) → ℝ) :
    avg (fun I W => a * f I W) = a * avg f := by simp only [avg,Law.smul]

theorem avg_le {f g : (Fin r → Fin n) → (Fin r → Fin z) → ℝ}
    (h : ∀ I W, f I W ≤ g I W) : avg f ≤ avg g := by
  exact Law.mono _ (fun I => Law.mono _ (h I))

theorem avg_digit {f g : (Fin r → Fin n) → (Fin r → Fin z) → ℝ} (j : Fin r)
    (h : ∀ I W, (z:ℝ)⁻¹*(∑ a, f I (Function.update W j a)) ≤ g I W) :
    avg f ≤ avg g := by
  apply Law.mono
  intro I
  rw [toss_E j (f I)]
  exact Law.mono _ (h I)

theorem avg_row {f g : (Fin r → Fin n) → (Fin r → Fin z) → ℝ} (j : Fin r)
    (h : ∀ I W, (n:ℝ)⁻¹*(∑ i, f (Function.update I j i) W) ≤ g I W) :
    avg f ≤ avg g := by
  unfold avg
  rw [toss_E j (fun I => (toss r z).E (f I))]
  apply Law.mono
  intro I
  rw [←Law.sumE _ (fun i => f (Function.update I j i)),←Law.smul]
  exact Law.mono _ (h I)

def family (p : ℝ) (P : (Fin r → Fin n) → (Fin r → Fin z) → Mask n) :=
  bind (toss r n) (fun I => bind (toss r z) (fun W => law p (P I W)))

theorem family_E (p : ℝ) (P : (Fin r → Fin n) → (Fin r → Fin z) → Mask n) (f : Board n→ℝ) :
    (family p P).E f = avg (fun I W => (law p (P I W)).E f) := by
  simp only [family,avg,bind_E]

#print axioms avg_digit
#print axioms avg_row
#print axioms family_E
end
end RoundBudget

