import R5Diagonal
import R5Theorem13

namespace RoundBudget
open Real MeasureTheory Paper01 Paper01.FirstReadNormalForm BinaryReduction.WholeWindow
open scoped Classical
noncomputable section
variable {n R h L m : ℕ} {s p q a : ℝ} {D : InputClass} {task : Task}
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel Filter
variable {Q C : ℝ}


variable [NeZero n]

/-- Any choice of algorithm class P between two explicit models.
Includes the usual expected budget with measurable decisions. -/
def Models (n : ℕ) [NeZero n] (D : InputClass) (t : Task) (s Q : ℝ) (P : ℕ → Prop) :=
  ∀ R, (Path n D t s R Q → P R) ∧ (P R → admits n D t s R Q)

theorem Models.compare {P : ℕ → Prop} (h : Models n D task s Q P)
    (weak : IsLeast {r | admits n D task s r Q} (minimum n D task s Q))
    (run : Path n D task s R Q) :
    IsLeast {r | P r} (Unified.opt P) ∧ minimum n D task s Q ≤ Unified.opt P ∧
    Unified.opt P ≤ R := by
  obtain ⟨m,u⟩ := Unified.attain (M:=P) ((h R).1 run)
  exact ⟨m,weak.2 ((h _).2 m.1),u⟩

theorem attained.models (g : attained n D task s q C) {P : ℕ → Prop}
    (h : Models n D task s (n*q) P) :
    IsLeast {r | P r} (Unified.opt P) ∧ timeBound n s q ≤ 24576*Unified.opt P ∧
    (Unified.opt P:ℝ) ≤ C*timeBound n s q := by
  obtain ⟨m,lo,_,R,run,u⟩ := g
  obtain ⟨l,a,b⟩ := h.compare m run
  exact ⟨l,lo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by norm_num)),
    (Nat.cast_le.mpr b).trans u⟩

omit [NeZero n] in
theorem theoremC_models :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (t : Task) (s q : ℝ),
      2*log (log n)/log n ≤ s → s < 1/2 → C*threshold n t s ≤ q → q ≤ (n:ℝ)*s^2/1000 →
      ∀ P, Models n D t s (n*q) P →
        IsLeast {r | P r} (Unified.opt P) ∧ timeBound n s q ≤ 24576*Unified.opt P ∧
        (Unified.opt P:ℝ) ≤ C*timeBound n s q := by
  obtain ⟨C,hC,ok⟩ := theoremC
  refine ⟨C,hC,?_⟩
  unfold productSpec at ok
  filter_upwards [ok] with n g
  intro _ D t s q hs hs2 hq hq' P h
  exact (g D t s q hs hs2 hq hq').models h

omit [NeZero n] in
theorem theorem13_models (hs : 0<s) (hs1 : s<1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (D : InputClass) (Q : ℝ),
      C*n ≤ Q → Q ≤ (n:ℝ)^2 →
      ∀ P, Models n D .value s Q P →
      IsLeast {r | P r} (Unified.opt P) ∧
      (depth n (Q/n):ℝ)/22 ≤ Unified.opt P ∧
      (Unified.opt P:ℝ) ≤ C*(depth n (Q/n):ℝ) := by
  obtain ⟨C,hC,ok⟩ := theorem13 hs hs1
  refine ⟨C,hC,?_⟩
  unfold exactSpec at ok
  filter_upwards [ok] with n g
  intro _ D Q hq hq' P h
  obtain ⟨m,lo,_,R,run,u⟩ := g D Q hq hq'
  obtain ⟨l,a,b⟩ := h.compare m (finite_path run)
  exact ⟨l,lo.trans (Nat.cast_le.mpr a),(Nat.cast_le.mpr b).trans u⟩

theorem between_constants {P : ℕ → Prop} {b B : ℝ} (sp : 0<s) (h : Models n D task s Q P)
    (weak : IsLeast {r | admits n D task s r Q} (minimum n D task s Q))
    (lo : b ≤ minimum n D task s Q*s)
    (strong : ∃ R, Path n D task s R Q ∧ (R:ℝ)*s ≤ B) :
    IsLeast {r | P r} (Unified.opt P) ∧ b ≤ Unified.opt P*s ∧ (Unified.opt P:ℝ)*s ≤ B := by
  obtain ⟨R,run,u⟩ := strong
  obtain ⟨l,a,v⟩ := h.compare weak run
  exact ⟨l,lo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) sp.le),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) sp.le).trans u⟩

#print axioms theoremC_models
#print axioms theorem13_models
#print axioms between_constants

end
end RoundBudget

