import SparseRun
import SparseDual
import SparseMix

/-! Sparse algorithm, complete threshold decision. The empty branch uses a
dual selector depending only on known rows. The feasible branch returns a
fixed function of the observed candidate sequence. The alternative for small
dimensions reads the full matrix. -/

namespace Paper01.Upper.SparseRun

open Finset
open scoped Classical
variable {m n : ℕ}

def Problem.A (p : Problem m n) (i : Fin m) (j : Fin n) := p.b i + p.c j + p.E i j
def Problem.V (p : Problem m n) (j : Fin n) := p.cutoff + p.c j

/-- A row answer certifies a floor and a column answer certifies a ceiling. -/
def correct (A : Fin m → Fin n → ℝ) (v ε : ℝ) :
    (Fin m → ℝ) ⊕ (Fin n → ℝ) → Prop
  | .inl x => x ∈ stdSimplex ℝ (Fin m) ∧ ∀ j, v-ε ≤ ∑ i, x i * A i j
  | .inr y => y ∈ stdSimplex ℝ (Fin n) ∧ ∀ i, ∑ j, A i j * y j ≤ v+ε

/-- Pick the first infeasible iterate, or combine the whole feasible trace. -/
noncomputable def test [Nonempty (Fin n)] (p : Problem m n) (S : Finset (Fin m)) (T : ℕ) :
    (Fin m → ℝ) ⊕ (Fin n → ℝ) :=
  if h : ∃ r : ℕ, r < T ∧ ¬ (p.K (p.run r)).Nonempty then
    .inl (SparseDual.rowPick p.A p.V (p.run (Nat.find h)).rows p.v S)
  else .inr (SparsePayoff.mixOutput T 2 p.τ p.y)

/-- End-to-end correctness for the threshold test in the normal-dimension
branch. No feasible-sequence, dual, mass, or candidate-payoff assumption. -/
theorem test_correct [Nonempty (Fin n)] (p : Problem m n) (S : Finset (Fin m)) (d T : ℕ)
    (ε : ℝ) (hT : 0 < T) (hε : 0 ≤ ε) (hτ : 0 ≤ p.τ)
    (hsum : 2*d*p.τ + 2/(T:ℝ)^2 ≤ ε) (hS : S.Nonempty)
    (top : ∀ i ∈ S, p.cutoff ≤ p.b i) (slack : (2:ℝ)*d/S.card ≤ ε)
    (amp : ∀ i j, |p.E i j| ≤ 2)
    (rowDeg : ∀ i, (SparsePayoff.support (p.E i)).card ≤ d)
    (colDeg : ∀ j, (univ.filter (fun i => p.E i j ≠ 0)).card ≤ d) :
    correct p.A p.v ε (test p S T) := by
  classical
  unfold test
  split
  next h =>
    let r := Nat.find h
    have empty : ¬ (SparseMass.feasible p.aug p.v (active (p.run r).rows)).Nonempty := (Nat.find_spec h).2
    have aug_eq : p.aug = fun (a : Option (Fin m)) (j : Fin n) =>
        match a with | none => p.V j | some i => p.A i j := by
      funext a j
      cases a <;> rfl
    rw [aug_eq] at empty
    apply SparseDual.rowPick_spec p.A p.V (p.run r).rows p.v ε S hS hε empty
    intro j
    have h := VirtualRow.replace_column S hS p.b p.c p.E p.A d 2 p.cutoff (by norm_num)
      (fun _ _ => rfl) top (fun i j => (abs_le.mp (amp i j)).1) colDeg j
    exact (sub_le_sub_left slack (p.V j)).trans h
  next h =>
    have feas (r : ℕ) (hr : r < T) : (p.K (p.run r)).Nonempty := by
      by_contra he
      exact h ⟨r,hr,he⟩
    have constraints (r : Fin T) := p.run_constraints r (feas r r.isLt)
    have massBound : (∑ r : Fin T, SparsePayoff.mass p.τ p.y r) ≤ 1 := by
      cases T with
      | zero => omega
      | succ T => exact p.run_mass T (fun r hr => feas r (by omega))
    have hcert := SparsePayoff.sparse_output_certificate p.b p.c p.E p.cutoff p.y
      (U := 2) hT (by norm_num) hτ (fun i j => (abs_le.mp (amp i j)).2) rowDeg
      (fun r => (constraints r).1) (fun r => (constraints r).2.1)
      (fun r => (constraints r).2.2) massBound
    refine ⟨hcert.1, fun i => (hcert.2 i).trans ?_⟩
    linarith

/-- Direct table fallback. Its data dependence is unrestricted precisely
because every entry is requested in this branch. -/
noncomputable def fullTest (A : Fin m → Fin n → ℝ) (v : ℝ) :
    (Fin m → ℝ) ⊕ (Fin n → ℝ) :=
  if hc : ∃ y ∈ stdSimplex ℝ (Fin n), ∀ i, ∑ j, A i j * y j ≤ v then
    .inr (Classical.choose hc)
  else if hr : ∃ x ∈ stdSimplex ℝ (Fin m), ∀ j, v < ∑ i, x i * A i j then
    .inl (Classical.choose hr)
  else .inl 0

theorem fullTest_correct [Nonempty (Fin m)] [Nonempty (Fin n)]
    (A : Fin m → Fin n → ℝ) (v ε : ℝ) (hε : 0 ≤ ε) :
    correct A v ε (fullTest A v) := by
  classical
  unfold fullTest
  split
  next h =>
    obtain ⟨hn,hb⟩ := Classical.choose_spec h
    exact ⟨hn, fun i => (hb i).trans (le_add_of_nonneg_right hε)⟩
  next h =>
    have hr := Paper01.GameAlternative.row_of_infeasible A v h
    rw [dif_pos hr]
    obtain ⟨hn,hb⟩ := Classical.choose_spec hr
    exact ⟨hn, fun j => (sub_le_self v hε).trans (hb j).le⟩

def TopOK (b : Fin n → ℝ) (M : ℕ) (w : Finset (Fin n) × ℝ) : Prop :=
  w.1.card = M ∧ (∀ i ∈ w.1, w.2 ≤ b i) ∧
    (∀ i ∉ w.1, b i ≤ w.2) ∧ (univ.filter (fun i => w.2 < b i)).card < M

noncomputable def topChoice (b : Fin n → ℝ) (M : ℕ) : Finset (Fin n) × ℝ :=
  if h : ∃ w, TopOK b M w then Classical.choose h else (∅, 0)

theorem topChoice_ok (b : Fin n → ℝ) (M : ℕ) (hm : 0 < M) (hf : M ≤ n) :
    TopOK b M (topChoice b M) := by
  obtain ⟨S,t,h⟩ := VirtualRow.top_rows_threshold b M hm (by simpa using hf)
  have hex : ∃ w, TopOK b M w := ⟨(S,t),h⟩
  simpa only [topChoice, dif_pos hex] using Classical.choose_spec hex

noncomputable def runProblem (b c : Fin n → ℝ) (E : Fin n → Fin n → ℝ)
    (v ε : ℝ) (d : ℕ) : Problem n n :=
  ⟨b,c,E,(topChoice b ⌈2*(d:ℝ)/ε⌉₊).2,ε/(4*d),v⟩

noncomputable def sparseStage [Nonempty (Fin n)] (b c : Fin n → ℝ) (E : Fin n → Fin n → ℝ)
    (v ε : ℝ) (d : ℕ) : (Fin n → ℝ) ⊕ (Fin n → ℝ) :=
  if 4*d+1 ≤ n ∧ ⌈2*(d:ℝ)/ε⌉₊ ≤ n then
    test (runProblem b c E v ε d) (topChoice b ⌈2*(d:ℝ)/ε⌉₊).1 ⌈Real.sqrt (4/ε)⌉₊
  else fullTest (fun i j => b i+c j+E i j) v

/-- Complete single-stage algorithm. Inputs are the additive baseline
representation and a bounded, degree-d residual. The stage never assumes a
pre-supplied top set, candidate sequence, or threshold certificate. -/
theorem sparseStage_correct [Nonempty (Fin n)] (b c : Fin n → ℝ) (E : Fin n → Fin n → ℝ)
    (v ε : ℝ) (d : ℕ) (hd : 0 < d) (hε : 0 < ε)
    (amp : ∀ i j, |E i j| ≤ 2)
    (rowDeg : ∀ i, (SparsePayoff.support (E i)).card ≤ d)
    (colDeg : ∀ j, (univ.filter (fun i => E i j ≠ 0)).card ≤ d) :
    correct (fun i j => b i+c j+E i j) v ε (sparseStage b c E v ε d) := by
  classical
  unfold sparseStage
  split
  next fits =>
    let M := ⌈2*(d:ℝ)/ε⌉₊
    let p := runProblem b c E v ε d
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hM : (2:ℝ)*d/ε ≤ M := Nat.le_ceil _
    have hMp : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)*d/ε) hM
    have hn : 0 < M := by exact_mod_cast hMp
    have htop := topChoice_ok b M hn fits.2
    have hs : (topChoice b M).1.Nonempty := card_pos.mp (htop.1.symm ▸ hn)
    have hslack : (2:ℝ)*d / (topChoice b M).1.card ≤ ε := by
      rw [htop.1]
      apply (div_le_iff₀ hMp).mpr
      linarith [(div_le_iff₀ hε).mp hM]
    obtain ⟨hT,hτ,hErr⟩ := SparsePayoff.sparse_parameters hd (by norm_num : (0:ℝ)<2) hε
    simp only [show (2:ℝ)*2 = 4 by norm_num] at hT hτ hErr
    exact test_correct p _ d _ ε hT hε.le hτ.le hErr hs htop.2.1 hslack amp rowDeg colDeg
  next _ => exact fullTest_correct _ _ _ hε.le

#print axioms test_correct
#print axioms sparseStage_correct
end Paper01.Upper.SparseRun

