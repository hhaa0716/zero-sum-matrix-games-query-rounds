import Batch2Tests
import GapNoiseEmpirical
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Batch2
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {r j : ℕ} {h z w : ℝ}

def tuple (r : ℕ) (p : I → ℝ) (a : Fin r → I) := ∏ i, p (a i)
def bag (a : Fin r → I) : Sym I r :=
  Sym.mk ((univ : Finset (Fin r)).val.map a) (by simp)
def empirical (a : Sym I r) (v : I → ℝ) :=
  ((a : Multiset I).map v).sum / r
def hit (h z : ℝ) (a : Sym I r) (v : I → ℝ) : ℝ :=
  if empirical a v < z-h/2 then 1 else 0
def short (h w : ℝ) (p v : I → ℝ) : ℝ :=
  if E p v ≤ w-h then 1 else 0

omit [Fintype I] in
theorem emp_eq (a : Fin r → I) (v : I → ℝ) :
    empirical (bag a) v = (∑ i, v (a i)) / r := by
  change (((univ : Finset (Fin r)).val.map a).map v).sum / r = _
  rw [Multiset.map_map]
  rfl

theorem iid_prob {p : I → ℝ} (hp : Prob p) (r : ℕ) :
    Prob (tuple r p) :=
  ⟨fun a => prod_nonneg fun i _ => hp.1 (a i), Paper01.GapNoiseEmpirical.mass p hp.2 r⟩

theorem iid_mgf {p v : I → ℝ} (hp : Prob p) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) (t : ℝ) :
    E (tuple r p) (fun a => exp (t * (empirical (bag a) v - E p v))) ≤
      exp (t^2 / (8*r)) := by
  simp only [emp_eq]
  exact Paper01.GapNoiseEmpirical.iid p v hp.1 hp.2 hv _ hr t

theorem chernoff {p v : I → ℝ} (hp : Prob p) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) {t u : ℝ} {f : (Fin r → I) → ℝ}
    (hf : ∀ a, f a = 0 ∨ f a = 1 ∧ u ≤ t * (empirical (bag a) v - E p v)) :
    E (tuple r p) f ≤ exp (t^2/(8*r) - u) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm,← E_mul]
  apply le_trans _ (iid_mgf hp hv hr t)
  apply E_mono (iid_prob hp r)
  intro a
  rcases hf a with e|⟨e,h⟩
  · rw [e,mul_zero];exact (exp_pos _).le
  · rw [e,mul_one];exact Real.exp_le_exp.mpr h

theorem false_hit {p v : I → ℝ} (hp : Prob p) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) (hh : 0 < h) (hz : z ≤ w) (fit : w ≤ E p v)
    (draws : 8*(j+1:ℝ) ≤ r*h^2) :
    E (tuple r p) (fun a => hit h z (bag a) v) ≤ exp (-4*(j+1:ℝ)) := by
  apply le_trans (b:=exp ((-2*r*h)^2/(8*r) - r*h^2))
  · apply chernoff hp hv hr
    intro a
    unfold hit
    split
    · rename_i e
      refine Or.inr ⟨rfl,?_⟩
      have m : h/2 ≤ E p v - empirical (bag a) v := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ (r:ℝ)*h by positivity)]
    · exact Or.inl rfl
  · rw [Real.exp_le_exp,show (-2*r*h)^2/(8*r) - r*h^2 = -(r*h^2)/2 by field_simp; ring]
    linarith

theorem true_hit {p v : I → ℝ} (hp : Prob p) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) (hh : 0 < h) (hz : w-h/8 ≤ z)
    (draws : 8*(j+1:ℝ) ≤ r*h^2) :
    short h w p v ≤ 2*alpha*E (tuple r p) (fun a => hit h z (bag a) v) := by
  have exp1 : exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have al : 3/5 ≤ alpha := by unfold alpha; linarith
  unfold short
  split
  · rename_i bad
    have miss : E (tuple r p) (fun a => 1 - hit h z (bag a) v) ≤ exp (-2) := by
      apply le_trans (b:=exp ((2*r*h)^2/(8*r) - 3*r*h^2/4))
      · apply chernoff hp hv hr
        intro a
        unfold hit
        split
        · exact Or.inl (by norm_num)
        · rename_i miss
          refine Or.inr ⟨by norm_num,?_⟩
          have m : 3*h/8 ≤ empirical (bag a) v - E p v := by linarith
          nlinarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ (r:ℝ)*h by positivity)]
      · rw [Real.exp_le_exp,show (2*r*h)^2/(8*r) - 3*r*h^2/4 =
            -(r*h^2)/4 by field_simp;ring]
        linarith [show 0 ≤ (j:ℝ) by positivity]
    rw [E_sub,E_const (iid_prob hp r),show (-2:ℝ) = -1 + -1 by norm_num, Real.exp_add] at miss
    have m : 21/25 ≤ E (tuple r p) (fun a => hit h z (bag a) v) := by
      nlinarith [exp_pos (-1)]
    nlinarith [mul_le_mul al m (by norm_num) (by linarith)]
  · have hn : 0 ≤ E (tuple r p) (fun a => hit h z (bag a) v) :=
      E_nn (iid_prob hp r) fun a => by unfold hit;split <;> norm_num
    exact mul_nonneg (by linarith) hn

#print axioms false_hit
#print axioms true_hit
end
end Batch2

