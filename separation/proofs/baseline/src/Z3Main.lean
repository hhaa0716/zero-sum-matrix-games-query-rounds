import Z3Start
import Z3Progress
import Z3Terminal
import S3End
import U3Ratio

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

open BinaryReduction.WholeWindow Complexity Filter

def algorithm : Protocol n (Match P) (ShowGame n) (Act n) M (charge P) (s/2) where
  visible := see P
  ask := readset
  update := next P
  out v := decode P v.f v.v
  cost v := v.cost
  ok := Reach P
  pot := credit P
  causal := known P
  initial _ _ p hp := initial_cover P p hp
  preserve _ _ _ _ _ _ d h := ⟨h.move d,rfl⟩
  progress _ h _ ht := progress_ok P h ht
  final _ h _ _ r := r.terminal h

theorem joint (hs : 0 < s) (D : InputClass) :
    Exact n D s M (4096*n*P.p*M) := by
  have a := (algorithm P).solve P.cp (by positivity) D
  rwa [show 2*(s/2)=s by ring] at a

theorem uniform_upper :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R (4000000000000000 * RangeProof.F n s) :=
  pathwise joint

theorem uniform_complexity {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s≤s0 →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ 4000000000000000*RangeProof.F n s) ∧
      ∃ R, Exact n D s R (4000000000000000*RangeProof.F n s) :=
  unified joint h0 h1

theorem fixed_complexity {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) →
      (c*n*log (log n) ≤ optimum P n D t s ∧
       optimum P n D t s ≤ (8000000000000000/s^2)*n*log (log n)) ∧
      ∃ R : ℕ, Exact n D s R ((8000000000000000/s^2)*n*log (log n)) :=
  fixed_rate joint hs hs'

theorem uniform_ratio {s0 α : ℝ} (h0 : 0<s0) (h1 : s0<1/2) (ha : α<1/2) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ P V, Between P → Between V →
      ∀ D D' t, (t = .gap ∨ t = .both) → ∀ s, (n:ℝ)^(-α) ≤ s → s≤s0 →
      c*log (1+RangeProof.D n s) ≤ optimum P n D t s / optimum V n D' .value s ∧
      optimum P n D t s / optimum V n D' .value s ≤ C*log (1+RangeProof.D n s) :=
  matched_ratio joint h0 h1 ha

theorem fixed_ratio {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ P V, Between P → Between V →
      ∀ D D' t, (t = .gap ∨ t = .both) →
        c*log (log n) ≤ optimum P n D t s / optimum V n D' .value s ∧
        optimum P n D t s / optimum V n D' .value s ≤ C*log (log n) :=
  fixed_separation joint hs hs'

#print axioms algorithm
#print axioms joint
#print axioms uniform_upper
#print axioms uniform_complexity
#print axioms fixed_complexity
#print axioms uniform_ratio
#print axioms fixed_ratio
end
end Thin

