import V2Lines
import V2Rule
import V2Hybrid

namespace Matched
open Finset Real Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {s : ℝ}

def table (A : Board n) (i j : Fin n) := val (A (i,j))
def value (A : Board n) := gameValue (table A)

theorem normalized (P : Fin n → Prop) [DecidablePred P] (F : Fin n → Fin n → ℝ)
    (h : ∀ i, (∑ j, if P j then F i j else 0) < 0) :
    ∃ y : Mix (Fin n), ∀ i, mean y (F i) ≤ 0 := by
  let w (j : Fin n) : ℝ := if P j then 1 else 0
  have hw (j) : 0 ≤ w j := by unfold w;split <;> norm_num
  have pos : 0 < ∑ j, w j := by
    by_cases e : ∃ j, P j
    · obtain ⟨j,hj⟩ := e
      exact lt_of_lt_of_le (show 0 < w j by simp [w,hj])
        (single_le_sum (fun k _ => hw k) (mem_univ _))
    · push Not at e
      simpa [e] using h 0
  let y : Mix (Fin n) := ⟨fun j => w j * (∑ k, w k)⁻¹,
    fun j => mul_nonneg (hw j) (inv_pos.mpr pos).le, by rw [← sum_mul,mul_inv_cancel₀ pos.ne']⟩
  refine ⟨y,fun i => ?_⟩
  have eq : mean y (F i) = (∑ j, if P j then F i j else 0) * (∑ k, w k)⁻¹ := by
    rw [mean,sum_mul]
    apply sum_congr rfl
    intro j _
    change w j * _ * _ = _
    by_cases e : P j <;> simp [w,e,mul_comm]
  rw [eq]
  exact mul_nonpos_of_nonpos_of_nonneg (h i).le (inv_pos.mpr pos).le

omit [NeZero n] in
theorem bounds01 (A : Board n) (x : Mix (Fin n)) :
    lower (table A) x 0 ∧ upper (table A) x 1 := by
  have le (i j : Fin n) : table A i j ∈ Set.Icc (0:ℝ) 1 := by
    unfold table val;split <;> simp
  exact sound_initial le x x

theorem lowValue (A : Board n) (a : Marks n) (h : ¬ ∃ i, weakBad s a i A) :
    value A ≤ 1/2-3*s := by
  obtain ⟨y,hy⟩ := normalized (fun j => a j) (fun i j => table A i j-(1/2-3*s))
    (fun i => lt_of_not_ge (fun e => h ⟨i,e⟩))
  apply (bounds_value (y:=y) (bounds01 A y).1 ?_).2
  intro i
  have e := hy i
  dsimp only [mean] at e
  simp only [mul_sub,sum_sub_distrib,← sum_mul,y.property.2,one_mul] at e
  exact sub_nonpos.mp e

theorem highValue {L : ℕ} (A : Board n) (z : Fin n → Idx L)
    (h : ¬ ∃ j, strongBad s z j A) : 1/2-s ≤ value A := by
  obtain ⟨x,hx⟩ := normalized (fun i => z i = none) (fun j i => (1/2-s)-table A i j)
    (fun j => lt_of_not_ge (fun e => h ⟨j,e⟩))
  apply (bounds_value (x:=x) ?_ (bounds01 A x).2).1
  intro j
  have e := hx j
  dsimp only [mean] at e
  simp only [mul_sub,sum_sub_distrib,← sum_mul,x.property.2,one_mul] at e
  exact sub_nonpos.mp e

theorem bad_of {P Q : Prop} (h : ¬Q → ¬P) : flag P ≤ flag Q := by
  by_cases e : Q
  · rw [flag_yes e];unfold flag;split <;> norm_num
  rw [flag_no e,flag_no (h e)]

theorem weakFixed (u : Row n) (a : Marks n) (hs : 0 < s) (hs1 : s ≤ 1)
    (low : ∀ i, -1 ≤ u i ∧ u i ≤ -8*s) :
    (bits u a).E (fun A => flag (1/2-3*s < value A)) ≤ n*∏ j, tilt s (a j) := by
  have h := (bits u a).union (weakBad s a)
    (fun i => weakLine a i hs hs1 (low i).1 (low i).2)
  rw [Fintype.card_fin] at h
  exact ((bits u a).mono (fun A => bad_of (fun e => not_lt_of_ge (lowValue A a e)))).trans h

theorem strongFixed {B ε : ℝ} {L : ℕ} (P : Pair L s B ε) (z : Fin n → Idx L)
    (a : Marks n) (hs : 0 < s) (hs1 : s ≤ 1/2) :
    (bits (P.b ∘ z) a).E (fun A => flag (value A < 1/2-s)) ≤ n*∏ i, tilt s (z i = none) := by
  have h := (bits (P.b ∘ z) a).union (strongBad s z)
    (fun j => strongLine P z a j hs hs1)
  rw [Fintype.card_fin] at h
  exact ((bits (P.b ∘ z) a).mono (fun A => bad_of (fun e => not_lt_of_ge (highValue A z e)))).trans h

#print axioms lowValue
#print axioms highValue
#print axioms weakFixed
#print axioms strongFixed
end
end Matched

