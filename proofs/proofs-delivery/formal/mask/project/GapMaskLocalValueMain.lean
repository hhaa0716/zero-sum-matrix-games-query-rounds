import GapMaskLocalValueBoard
import GapMaskLocalValueCount

/-! Single-batch scalar estimation of the actual local game, when the
fixed public pools are given and every matrix entry outside one wing has
already been disclosed. Only the row-first/column-exterior wing varies. -/
open MeasureTheory
namespace Paper01.GapMaskLocalValueMain
open Adaptive Finset GapCutLocal BinaryReduction.FrontTwoBatch FrontHistLocal
open GapMaskLocalValueBoard
open scoped Classical
noncomputable section

variable {n H : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Geometry known before asking for any entry in the wing. -/
structure Layout (n H : ℕ) where
  P : Fin (H+1) → Set (Fin n)
  Q : Fin (H+1) → Set (Fin n)
  b : Fin (H+1) → ℝ
  monP : Monotone P
  monQ : Monotone Q
  rowNonempty : (P 0).Nonempty
  colNonempty : (Q 0).Nonempty
  betaNonneg : 0 ≤ b (Fin.last H)
  betaLeOne : b (Fin.last H) ≤ 1
  betaLeast : ∀ k, b (Fin.last H) ≤ b k

def beta (L : Layout n H) := L.b (Fin.last H)

def wing (L : Layout n H) : Finset (Cell n) :=
  (L.P 0).toFinset ×ˢ ((L.Q (Fin.last H)).toFinset)ᶜ

def visible (L : Layout n H) (A : Board n) : Prop :=
  ∀ a, a ∉ wing L → A a = background (L.Q (Fin.last H)) a

def value (L : Layout n H) (A : Board n) : ℝ :=
  (solve (mat A) L.P L.Q L.b L.monP L.monQ L.rowNonempty L.colNonempty
    (fun k => L.betaNonneg.trans (L.betaLeast k))).w

def success (L : Layout n H) (η : ℝ) (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → ℝ) (A : Board n) : Set Ω :=
  {ω | |out ω (run (ask ω) (fun _ => A) 1)-value L A| ≤ η}

def hard (L : Layout n H) (A : Board n) : Prop :=
  ∃ z ∈ wing L,
    A = weak (L.Q (Fin.last H)) z.1 z.2 ∨ A = strong (L.Q (Fin.last H)) z.1

def wingSize (L : Layout n H) : ℕ :=
  (L.P 0).toFinset.card * (n - (L.Q (Fin.last H)).toFinset.card)

theorem wing_card (L : Layout n H) : (wing L).card = wingSize L := by
  simp [wing,wingSize,Finset.card_compl]

/-- The lower bound holds even under the finite strong/weak promise.
It can therefore be compared with a solver specialized to these boards. -/
theorem family_expected (L : Layout n H) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η : ℝ) (sep : 2*η < beta L)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (works : ∀ A : Board n, hard L A →
      MeasurableSet (success L η ask out A) ∧
        (2/3:ℝ) ≤ μ.real (success L η ask out A))
    (cost : Ω → ℝ) (integrable : Integrable cost μ)
    (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ cost ω) :
    (wingSize L : ℝ)/3 ≤ ∫ ω, cost ω ∂μ := by
  let S := L.Q (Fin.last H)
  let W := wing L
  let key : W ↪ Cell n := ⟨Subtype.val,Subtype.val_injective⟩
  have loc (z : W) : z.val.1 ∈ L.P 0 ∧ z.val.2 ∉ S := by
    simpa [W,wing,S] using z.property
  let A (z : W) := weak S z.val.1 z.val.2
  let B (z : W) := strong S z.val.1
  obtain ⟨j0,hj0⟩ := L.colNonempty
  have va (z : W) : value L (A z) = 1-beta L :=
    weak_w L.monP L.monQ (loc z).1 hj0 (loc z).2 L.betaNonneg L.betaLeOne L.betaLeast _
  have vb (z : W) : value L (B z) = 1 :=
    strong_w L.monP L.monQ (loc z).1 hj0 (fun k => L.betaNonneg.trans (L.betaLeast k)) _
  have wa (z : W) := works (A z) ⟨z,z.property,Or.inl rfl⟩
  have wb (z : W) := works (B z) ⟨z,z.property,Or.inr rfl⟩
  have bound := GapMaskLocalValueCount.envelope μ key A B
    (fun z a ne => agree_off S z.val.1 z.val.2 ne)
    (fun z => value L (A z)) (fun z => value L (B z)) η
    (fun z => by rw [va,vb]; linarith)
    ask out (fun z => (wa z).1) (fun z => (wb z).1)
    (fun z => (wa z).2) (fun z => (wb z).2) cost integrable charged
  simpa [W,wing_card] using bound

/-- Random tapes may have arbitrary laws. All binary boards off the
public background are allowed inside the wing. -/
theorem expected (L : Layout n H) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η : ℝ) (sep : 2*η < beta L)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (works : ∀ A : Board n, (∀ a, A a = 0 ∨ A a = 1) → visible L A →
      MeasurableSet (success L η ask out A) ∧
        (2/3:ℝ) ≤ μ.real (success L η ask out A))
    (cost : Ω → ℝ) (integrable : Integrable cost μ)
    (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ cost ω) :
    (wingSize L : ℝ)/3 ≤ ∫ ω, cost ω ∂μ := by
  apply family_expected L μ η sep ask out _ cost integrable charged
  intro A ⟨z,hm,hz⟩
  have loc : z.1 ∈ L.P 0 ∧ z.2 ∉ L.Q (Fin.last H) := by simpa [wing] using hm
  rcases hz with rfl|rfl
  · refine works _ (weak_binary _ _ _) (fun a ha => ?_)
    apply weak_public_off _ _ loc.1 loc.2 a
    simpa [wing] using ha
  · refine works _ (strong_binary _ _) (fun a ha => ?_)
    apply strong_public_off _ _ loc.1 a
    simpa [wing] using ha

theorem fixed (L : Layout n H) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η : ℝ) (sep : 2*η < beta L)
    (ask : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → ℝ)
    (works : ∀ A : Board n, (∀ a, A a = 0 ∨ A a = 1) → visible L A →
      MeasurableSet (success L η ask out A) ∧
        (2/3:ℝ) ≤ μ.real (success L η ask out A))
    (q : ℝ) (charged : ∀ ω, ((ask ω 0 []).length : ℝ) ≤ q) :
    (wingSize L : ℝ)/3 ≤ q := by
  simpa using expected L μ η sep ask out works (fun _ => q) (integrable_const q) charged

#print axioms expected
#print axioms fixed
#print axioms family_expected
end
end Paper01.GapMaskLocalValueMain
