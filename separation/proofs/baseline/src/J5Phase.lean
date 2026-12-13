import J5Contract
import V2Tail
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

abbrev Block (J : Type) := J × Bool
abbrev Hidden (k : ℕ) (J : Type) := Fin k → Block J
def width (J : Type) [Fintype J] : ℝ := Fintype.card J
theorem width_pos : 0 < width J := by unfold width;positivity

def observe (j : J) (b : Block J) := if j = b.1 then rad b.2 else 0
inductive Phase (J : Type)
  | found (b : Block J)
  | unknown (V : Finset J) (non : V.Nonempty)

namespace Phase

def status : Phase J → ℝ
  | .found b => rad b.2
  | .unknown _ _ => 0

def debt {A : Type} [Fintype A] : Phase A → ℝ
  | .found _ => 0
  | .unknown V _ => 1-V.card/width A

theorem nn (d : Phase J) : 0 ≤ d.debt := by
  cases d with
  | found => exact le_rfl
  | unknown V _ =>
    rw [debt,sub_nonneg,div_le_one width_pos]
    unfold width;exact_mod_cast card_le_univ V

omit [Nonempty J] in
theorem restricted (V : Finset J) (f : J → ℝ) :
    (∑ i, if i ∈ V then f i else 0) = ∑ i ∈ V, f i := by
  rw [←sum_subset (subset_univ V) (f:=fun i => if i ∈ V then f i else 0)
    (fun i _ h => if_neg h)]
  exact sum_congr rfl (fun i hi => if_pos hi)

def law : Phase J → Law (Block J)
  | .found b => ⟨fun x => if x=b then 1 else 0,by intro x;split <;> norm_num,by simp⟩
  | .unknown V h =>
    ⟨fun x => if x.1 ∈ V then 1/(2*(V.card:ℝ)) else 0,
      by intro x;split <;> positivity,
      by
        have p : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr h
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool,sum_add_distrib,restricted V (fun _ => 1/(2*(V.card:ℝ))),
          sum_const,nsmul_eq_mul]
        field_simp
        ring⟩

omit [Nonempty J] in
theorem fixed (b : Block J) (f : Block J → ℝ) : (found b).law.E f = f b := by
  simp [law,Law.E]

omit [Nonempty J] in
theorem fresh (V : Finset J) (h : V.Nonempty) (f : Block J → ℝ) :
    (unknown V h).law.E f = (∑ j ∈ V, (f (j,true) + f (j,false))) / (2*(V.card:ℝ)) := by
  rw [Law.E,Fintype.sum_prod_type]
  simp only [law,Fintype.sum_bool,ite_mul,zero_mul,sum_add_distrib,
    restricted V (fun i => 1/(2*(V.card:ℝ))*f (i,true)),
    restricted V (fun i => 1/(2*(V.card:ℝ))*f (i,false)),←mul_sum]
  ring

omit [Nonempty J] in
theorem avg (d : Phase J) : d.law.E (fun x => rad x.2) = d.status := by
  cases d with
  | found b => rw [fixed];rfl
  | unknown V h => rw [fresh];simp [rad,status]

def Certain (j : J) (d : Phase J) : Prop :=
  ∃ x : ℝ, ∀ b, 0 < d.law.wt b → observe j b = x

omit [Nonempty J] in
theorem hit (j : J) (b : Block J) : Certain j (.found b) := by
  refine ⟨observe j b,fun c h => ?_⟩
  by_cases e : c=b
  · rw [e]
  simp [law,e] at h

omit [Nonempty J] in
theorem miss {j : J} {V : Finset J} (h : V.Nonempty) (e : j ∉ V) :
    Certain j (.unknown V h) := by
  refine ⟨0,fun b hb => ?_⟩
  unfold observe
  split
  next eq =>
    rw [eq] at e
    simp [law,e] at hb
  next => rfl

theorem peel (d : Phase J) (j : J) (f : Block J → ℝ) (m a : ℝ)
    (h : ∀ e : Phase J, Certain j e →
      e.law.E f ≤ (m+e.status)^2+e.debt+a) :
    d.law.E f ≤ (m+d.status)^2+d.debt+a+2/width J := by
  have pw : 0 < width J := width_pos
  cases d with
  | found b => exact (h _ (hit j b)).trans (le_add_of_nonneg_right (by positivity))
  | unknown V hv =>
    by_cases e : j ∈ V
    · have plus := h _ (hit j (j,true))
      have minus := h _ (hit j (j,false))
      rw [fixed] at plus minus
      simp only [status,debt,rad,if_true,Bool.false_eq_true,if_false] at plus minus
      let W := V.erase j
      let g (x : J) := f (x,true)+f (x,false)
      have count : (W.card:ℝ)+1 = V.card := by
        exact_mod_cast card_erase_add_one e
      have le : ∑ x ∈ W, g x ≤ (m^2+(1-W.card/width J)+a)*(2*W.card) := by
        by_cases non : W.Nonempty
        · have p : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr non
          have l := h _ (miss non (j:=j) (by simp [W]))
          rw [fresh,status,debt,add_zero,div_le_iff₀ (by positivity)] at l
          exact l
        simp [not_nonempty_iff_eq_empty.mp non]
      have p : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr hv
      rw [fresh,status,debt,add_zero,div_le_iff₀ (by positivity),
        ← sum_erase_add _ _ e]
      change (∑ x ∈ W, g x) + (f (j,true)+f (j,false)) ≤ _
      rw [←count]
      simp only [div_eq_mul_inv] at le ⊢
      linarith only [le,plus,minus,inv_pos.mpr pw]
    · exact (h _ (miss hv e)).trans (le_add_of_nonneg_right (by positivity))

#print axioms peel
end Phase
end
end J5Hard