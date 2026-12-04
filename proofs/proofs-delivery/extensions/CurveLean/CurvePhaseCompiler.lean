import TightCross

/-! Simulate a larger virtual board using original row labels. A full virtual
line is computed from one full original line and public phase labels. -/
namespace Paper01.CurvePhaseCompiler
open BinaryReduction.FrontTwoBatch Adaptive
noncomputable section
variable {n N l k : ℕ} {S W : Type}

def lift (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (A : Board n) : Board N := fun p => encode p.1 p.2 (A (π p.1,π p.2))

private def labels {m : ℕ} (π : Fin N → Fin n) (p : Emp N m) : Emp n m :=
  ⟨π ∘ p.rows,π ∘ p.cols⟩

def project (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (K : TightCross.Kernel N l k S W) : TightCross.Kernel n l k S W where
  initial := K.initial
  candidates t s := labels π (K.candidates t s)
  select t s a := K.select t s (fun i j =>
    encode ((K.candidates t s).rows i) ((K.candidates t s).cols j) (a i j))
  chosen t s w := labels π (K.chosen t s w)
  update t s w r c := K.update t s w
    (fun i j => encode ((K.chosen t s w).rows i) j (r i (π j)))
    (fun i j => encode i ((K.chosen t s w).cols j) (c (π i) j))

theorem states (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (K : TightCross.Kernel N l k S W) (A : Board n) (B : ℕ) :
    TightCross.states (project π encode K) A B = TightCross.states K (lift π encode A) B := by
  induction B with
  | zero => rfl
  | succ b ih =>
    simp only [TightCross.states,ih]
    rfl

theorem actual (π : Fin N → Fin n) (encode : Fin N → Fin N → ℚ → ℚ)
    (K : TightCross.Kernel N l k S W) (A : Board n) (B : ℕ) :
    let P := project π encode K
    let tr := run (TightCross.rule P) (fun _ => A) (2*B)
    tr.length = 2*B ∧ queryCount tr ≤ min (n^2) (B*(l*l+2*n*k)) ∧
      TightCross.readout P B tr = TightCross.states K (lift π encode A) B := by
  obtain ⟨rounds,paid,decoded⟩ := TightCross.actual (project π encode K) A B
  exact ⟨rounds,paid,decoded.trans (states π encode K A B)⟩

#print axioms actual
end
end Paper01.CurvePhaseCompiler
