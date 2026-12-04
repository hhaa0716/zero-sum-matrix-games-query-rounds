import GapExecSolver

/-! Information carried by uniform payoff evaluation on the actual tiered
local polytopes. The evaluator need not be a matrix or linear in its arguments. -/
namespace Paper01.GapMaskProbe
open Finset GapCutLocal FrontBlind
open scoped Classical
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {H : ℕ}

def atom (i : K) (a : ℝ) (k : K) : ℝ := if k = i then a else 0

def blend (i j : K) (t : ℝ) (k : K) : ℝ := atom i (1-t) k + atom j t k

private theorem one_mem {P : Fin (H+1) → Set K} {b : Fin (H+1) → ℝ}
    (hP : Monotone P) {i : K} (hi : i ∈ P 0) (hb : ∀ k, 0 ≤ b k) :
    atom i 1 ∈ poly P b := by
  refine ⟨⟨fun k => by simp [atom]; positivity, by simp [atom]⟩,?_⟩
  intro k
  have h := hP (Fin.zero_le k) hi
  simpa [FrontCover.outside,atom,h] using hb k

theorem blend_mem {P : Fin (H+1) → Set K} {b : Fin (H+1) → ℝ}
    (hP : Monotone P) {i : K} (hi : i ∈ P 0) (j : K) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hb : ∀ k, t ≤ b k) :
    blend i j t ∈ poly P b := by
  refine ⟨⟨fun k => ?_,?_⟩,?_⟩
  · unfold blend atom
    split <;> split <;> linarith
  · simp [blend,atom,sum_add_distrib]
  · intro k
    have h := hP (Fin.zero_le k) hi
    by_cases hj : j ∈ P k
    · simpa [FrontCover.outside,blend,atom,sum_add_distrib,h,hj] using ht.trans (hb k)
    · simpa [FrontCover.outside,blend,atom,sum_add_distrib,h,hj] using hb k

private theorem dot_atom (i : K) (v : ℝ) (f : K → ℝ) :
    Upper.DenseTransfer.dot (atom i v) f = v*f i := by
  simp [Upper.DenseTransfer.dot,atom,ite_mul]

private theorem dot_blend (i j : K) (t : ℝ) (f : K → ℝ) :
    Upper.DenseTransfer.dot (blend i j t) f = (1-t)*f i+t*f j := by
  unfold blend
  rw [Upper.DenseTransfer.dot_add_weights,dot_atom,dot_atom]

def Accurate (P : Fin (H+1) → Set I) (Q : Fin (H+1) → Set J) (b : Fin (H+1) → ℝ)
    (M : I → J → ℝ) (out : (I → ℝ) → (J → ℝ) → ℝ) (e : ℝ) : Prop :=
  ∀ x ∈ poly P b, ∀ y ∈ poly Q b, |out x y - pay M x y| ≤ e

def Binary (M : I → J → ℝ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

private theorem bits {a c t e : ℝ} (ha : a=0 ∨ a=1) (hc : c=0 ∨ c=1)
    (sep : 2*e < t) (bd : |t*a-t*c| ≤ 2*e) : a=c := by
  obtain ⟨lo,hi⟩ := abs_le.mp bd
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith

/-- One uniform evaluator pins down every entry of each row and column
whose label occurs in the first pool. The anchor entries need not be public.
Repeated draws are immaterial since both initial pools are sets. -/
theorem strips_agree {P : Fin (H+1) → Set I} {Q : Fin (H+1) → Set J}
    {b : Fin (H+1) → ℝ} (hP : Monotone P) (hQ : Monotone Q)
    (nP : (P 0).Nonempty) (nQ : (Q 0).Nonempty)
    {t e : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hb : ∀ k, t ≤ b k) (sep : 2*e<t)
    {A B : I → J → ℝ} (hA : Binary A) (hB : Binary B)
    {out : (I → ℝ) → (J → ℝ) → ℝ} (ga : Accurate P Q b A out e)
    (gb : Accurate P Q b B out e) (i : I) (j : J) (pos : i∈P 0 ∨ j∈Q 0) :
    A i j = B i j := by
  have compare (x : I → ℝ) (hx : x∈poly P b) (y : J → ℝ) (hy : y∈poly Q b) :
      |pay A x y - pay B x y| ≤ 2*e := by
    have h := abs_le.mp (ga _ hx _ hy)
    have l := abs_le.mp (gb _ hx _ hy)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn k := ht.trans (hb k)
  have core (u : I) (hu : u∈P 0) (v : J) (hv : v∈Q 0) : A u v = B u v := by
    have found := compare _ (one_mem hP hu hn) _ (one_mem hQ hv hn)
    simp only [pay,dot_atom,one_mul] at found
    apply bits (t:=1) (e:=e) (hA u v) (hB u v) (sep.trans_le ht1)
    simpa using found
  rcases pos with hi|hj
  · obtain ⟨j₀,hj₀⟩ := nQ
    have found := compare _ (one_mem hP hi hn) _ (blend_mem hQ hj₀ j ht ht1 hb)
    simp only [pay,dot_atom,one_mul,dot_blend,core i hi j₀ hj₀] at found
    apply bits (hA i j) (hB i j) sep
    simpa only [add_sub_add_left_eq_sub] using found
  · obtain ⟨i₀,hi₀⟩ := nP
    have found := compare _ (blend_mem hP hi₀ i ht ht1 hb) _ (one_mem hQ hj hn)
    simp only [pay,dot_blend,dot_atom,one_mul,core i₀ hi₀ j hj] at found
    apply bits (hA i j) (hB i j) sep
    simpa only [add_sub_add_left_eq_sub] using found

#print axioms strips_agree
end
end Paper01.GapMaskProbe
