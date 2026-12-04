import GapEndPhaseRun

/-! A single bounded phase has finite support even though the type of all
histories is infinite. Coding only its newly accepted moves keeps this
support independent of the anchor and its position in the outer tape. -/
namespace Paper01.GapEndFinitePhase
open GapEnd GapEndPhaseRun
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ}

abbrev Code (n B : ℕ) := (l : Fin (B+1)) × (Fin l.val → Fin n × Fin n)

def unpack {B : ℕ} (s : Code n B) : Hist n := List.ofFn s.2

def pack (B : ℕ) (h : Hist n) : Code n B :=
  if hh : h.length ≤ B then ⟨⟨h.length,by omega⟩, h.get⟩
  else ⟨⟨0,by omega⟩,fun i => Fin.elim0 i⟩

theorem unpack_pack (B : ℕ) (h : Hist n) (hh : h.length ≤ B) : unpack (pack B h) = h := by
  rw [pack,dif_pos hh]
  exact List.ofFn_get h

private theorem frozen {B : ℕ} (f : Hist n → ℝ) (h : Hist n) (hh : h.length ≤ B) :
    f h = ∑ s : Code n B, (if pack B h = s then (1:ℝ) else 0) * f (unpack s) := by
  simp [ite_mul,hh,unpack_pack]

theorem finite_sum [NeZero n] (A : Board n) (t : ℝ) (anchor : Hist n) (T m B : ℕ)
    (f : Hist n → ℝ) (b : ℕ) (hp : Hist n) (hh : hp.length+b ≤ B) :
    phaseMean A t anchor T m f b hp =
      ∑ s : Code n B, phaseMean A t anchor T m (fun h => if pack B h = s then 1 else 0)
        b hp * f (unpack s) := by
  induction b generalizing hp with
  | zero => exact frozen f hp (by omega)
  | succ b ih =>
    by_cases stop : m ≤ hp.length ∨ T ≤ hp.length + anchor.length
    · simpa only [phaseMean,if_pos stop] using frozen (B:=B) f hp (by omega)
    · simp only [phaseMean,if_neg stop]
      calc
        _ = ∑ o, GapEndProposal.mass A t anchor hp o *
          (∑ s : Code n B, phaseMean A t anchor T m (fun h => if pack B h = s then 1 else 0)
            b (advance hp o) * f (unpack s)) := by
              apply Finset.sum_congr rfl
              intro o _
              rw [← ih (advance hp o) (by cases o <;> simp [advance] <;> omega)]
        _ = _ := by
          simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
          rw [Finset.sum_comm]

#print axioms finite_sum
end
end Paper01.GapEndFinitePhase
