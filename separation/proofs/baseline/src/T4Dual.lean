import Batch2Minimax
import Mathlib.Topology.Order.IntermediateValue

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev V (n : ℕ) := Fin n → ℝ
def weight (z : V n) (a : ℝ) (i : Fin n) := ((z i + a)⁻¹)^2

theorem normal (z : V n) : ∃ a : ℝ, (∀ i, 0 < z i + a) ∧ Prob (weight z a) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ z univ_nonempty
  let l := 1 - z i
  let u := √(n:ℝ) - z i
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hs : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr h1
  have lu : l ≤ u := sub_le_sub_right hs _
  have p (j : Fin n) (a : ℝ) (h : l ≤ a) : 0 < z j+a := by
    unfold l at h; linarith [hi j (mem_univ j)]
  have con : ContinuousOn (fun a => ∑ j, weight z a j) (Set.Icc l u) := by
    apply continuousOn_finsetSum
    intro j _
    exact ((continuousOn_const.add continuousOn_id).inv₀ (fun a ha =>
      (p j a ha.1).ne')).pow 2
  have left : 1 ≤ ∑ j, weight z l j := by
    have t : weight z l i = 1 := by simp [weight,l]
    exact t.ge.trans (single_le_sum (f:=weight z l) (fun _ _ => sq_nonneg _) (mem_univ i))
  have right : ∑ j, weight z u j ≤ 1 := by
    calc
      _ ≤ ∑ _j : Fin n, (n:ℝ)⁻¹ := sum_le_sum fun j _ => by
        have pos : 0 < (n:ℝ) := by positivity
        have big : √(n:ℝ) ≤ z j + u := by unfold u;linarith [hi j (mem_univ j)]
        rw [weight,inv_pow]
        exact inv_anti₀ pos (show (n:ℝ) ≤ (z j+u)^2 by nlinarith [Real.sq_sqrt pos.le])
      _ = 1 := by simp
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' lu con (show (1:ℝ) ∈ _ from ⟨right,left⟩)
  exact ⟨a,fun j => p j a ha.1,fun _ => sq_nonneg _,eq⟩

def root (z : V n) := (normal z).choose
def x (z : V n) := weight z (root z)
theorem px (z : V n) : Prob (x z) := (normal z).choose_spec.2
theorem pos (z : V n) (i : Fin n) : 0 < z i + root z := (normal z).choose_spec.1 i
def dual (z : V n) (a : ℝ) := -a - ∑ i, (z i + a)⁻¹
def phi (z : V n) := dual z (root z)

theorem optimal (z : V n) (a : ℝ) (ha : ∀ i, 0 < z i + a) :
    dual z a ≤ phi z := by
  have h (i : Fin n) : (z i+root z)⁻¹ - x z i * (a-root z) ≤ (z i+a)⁻¹ := by
    have p := pos z i
    have q := ha i
    unfold x weight
    field_simp
    nlinarith [sq_nonneg (a-root z)]
  have b := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,← sum_mul,(px z).2] at b
  unfold phi dual;linarith

theorem initial : -2*√(n:ℝ) ≤ phi (0 : V n) := by
  have p : 0 < √(n:ℝ) := sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  apply le_trans _ (optimal 0 (√(n:ℝ)) (by simpa using p))
  simp only [dual,Pi.zero_apply,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e : (n:ℝ)*(√(n:ℝ))⁻¹ = √(n:ℝ) := by field_simp; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))]
  linarith

theorem upper {p : V n} (hp : Prob p) (z : V n) : phi z ≤ E p z := by
  have h : 0 ≤ ∑ i, p i*(z i+root z) :=
    sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (pos z i).le)
  simp only [mul_add,sum_add_distrib,← sum_mul,hp.2] at h
  have r : 0 ≤ ∑ i, (z i+root z)⁻¹ := sum_nonneg (fun i _ => (inv_pos.mpr (pos z i)).le)
  unfold phi dual E;linarith

#print axioms normal
#print axioms optimal
#print axioms initial
#print axioms upper
end
end Bandit

