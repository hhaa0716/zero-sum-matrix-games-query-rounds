import IntervalSolver
import InverseMix
import Mathlib.Tactic

/-! Page 2 of the manuscript. Exact optimality of inverse-excess weights,
and the diagonal family, including its five-by-five special case. -/
namespace Paper01.ManuscriptMixing
open Finset Paper01.Upper.IntervalSolver Paper01.Upper.InverseMix
open scoped BigOperators
noncomputable section

def peak {T : ℕ} [NeZero T] (e : Fin T → ℝ) (x : Mix (Fin T)) :=
  univ.sup' univ_nonempty (fun i => x.val i * e i)

theorem inverse_optimal {T : ℕ} [NeZero T] (e : Fin T → ℝ) (he : ∀ i, 0 < e i) :
    let z := ∑ i, 1 / e i
    IsLeast {p | ∃ x : Mix (Fin T), p = peak e x} (1 / z) ∧
      1 / z ≤ (∑ i, e i) / (T:ℝ)^2 := by
  let z := ∑ i, 1 / e i
  have hz : 0 < z := inverse_total_pos (NeZero.pos T) he
  let x : Mix (Fin T) := ⟨fun i => (1/e i)/z, inverseWeight_simplex (NeZero.pos T) e he⟩
  have flat (i : Fin T) : x.val i * e i = 1/z := by
    change (1/e i)/z * e i = 1/z
    field_simp [(he i).ne',hz.ne']
  refine ⟨⟨⟨x,?_⟩,?_⟩,?_⟩
  · simp [peak,flat,z]
  · rintro _ ⟨y,rfl⟩
    apply (div_le_iff₀ hz).2
    calc
      (1:ℝ) = ∑ i, y.val i := y.property.2.symm
      _ ≤ ∑ i, peak e y * (1/e i) := by
        apply sum_le_sum
        intro i _
        have h := le_sup' (fun k => y.val k * e k) (mem_univ i)
        simpa [peak, ← mul_assoc, (he i).ne'] using
          (mul_le_mul_of_nonneg_right h (one_div_nonneg.mpr (he i).le))
      _ = peak e y * z := by rw [mul_sum]
  · have h := harmonic e he
    have hT : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
    apply (div_le_div_iff₀ hz (sq_pos_of_pos hT)).2
    simpa [z] using h

/-- The distinguished action, the k small diagonal terms, and the zero action. -/
abbrev Act (k : ℕ) := Option (Option (Fin k))

def diagonal (k : ℕ) : Act k → ℝ
  | none => 0
  | some none => 1
  | some (some _) => 1/(k:ℝ)

def board (k : ℕ) (i j : Act k) : ℝ := if i=j then diagonal k i else 0

def candidate {k : ℕ} (a b : ℝ) : Act k → ℝ
  | none => 0
  | some none => a
  | some (some _) => b

/-- With T=k+1 nonzero example columns, their unweighted excesses sum to two. -/
theorem total_excess {k : ℕ} (hk : 0<k) :
    Fintype.card (Act k) = k+2 ∧ ∑ i : Act k, diagonal k i = 2 := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · simp [Act]
  · simp [Fintype.sum_option,diagonal,h]
    ring

def strategy (k : ℕ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (sum : a+k*b=1) : Mix (Act k) :=
  ⟨candidate a b, fun i => by cases i with
    | none => exact le_rfl
    | some i => cases i <;> assumption,
    by simpa [Fintype.sum_option, candidate, add_comm] using sum⟩

theorem gap_formula (k : ℕ) {x y : Mix (Act k)} {p : ℝ}
    (maxrow : ∀ i, y.val i * diagonal k i ≤ p)
    (attain : y.val (some none) = p) : fullGap (board k) x y = p := by
  have diag (i : Act k) : 0 ≤ diagonal k i := by
    cases i with
    | none => rfl
    | some i => cases i <;> simp [diagonal]
  have row (i : Act k) : mean y (board k i) = y.val i * diagonal k i := by
    simp [mean,board,mul_ite]
  have col (j : Act k) : mean x (fun i => board k i j) = x.val j * diagonal k j := by
    simp [mean,board,mul_ite]
  have lo : univ.inf' univ_nonempty (fun j => mean x (fun i => board k i j)) = 0 := by
    apply le_antisymm
    · exact (inf'_le _ (mem_univ (none : Act k))).trans (by simp [col,diagonal])
    · exact le_inf' _ _ (fun j _ => col j ▸ mul_nonneg (x.property.1 j) (diag j))
  have hi : univ.sup' univ_nonempty (fun i => mean y (board k i)) = p := by
    apply le_antisymm
    · exact sup'_le _ _ (fun i _ => row i ▸ maxrow i)
    · exact (show p ≤ mean y (board k (some none)) by simp [row,attain,diagonal]).trans
        (le_sup' (fun i => mean y (board k i)) (mem_univ (some none : Act k)))
  simp [fullGap,hi,lo]

/-- The last column vanishes and the first k+1 columns are played with equal
weights or weights proportional to (1,k,...,k). -/
theorem diagonal_family {k : ℕ} (hk : 0 < k) :
    gameValue (board k) = 0 ∧
    ∃ u w : Mix (Act k), (∀ x, fullGap (board k) x u = 1/((k:ℝ)+1)) ∧
      (∀ x, fullGap (board k) x w = 1/(1+(k:ℝ)^2)) ∧
      u.val = candidate (1/((k:ℝ)+1)) (1/((k:ℝ)+1)) ∧
      w.val = candidate (1/(1+(k:ℝ)^2)) ((k:ℝ)/(1+(k:ℝ)^2)) := by
  have h : 0<(k:ℝ) := by exact_mod_cast hk
  have h₁ : 1≤(k:ℝ) := by exact_mod_cast hk
  let u := strategy k (a:=1/((k:ℝ)+1)) (b:=1/((k:ℝ)+1)) (by positivity) (by positivity)
    (by field_simp; ring)
  let w := strategy k (a:=1/(1+(k:ℝ)^2)) (b:=(k:ℝ)/(1+(k:ℝ)^2)) (by positivity) (by positivity)
    (by field_simp)
  let zero : Mix (Act k) := ⟨Pi.single none 1,single_mem_stdSimplex ℝ _⟩
  have pure (f : Act k → ℝ) : mean zero f = f none := by simp [mean,zero,Pi.single_apply]
  have bounds := bounds_value (A:=board k) (x:=zero) (y:=zero) (l:=0) (u:=0)
    (fun j => by simp [pure,board,diagonal]) (fun i => by cases i <;> simp [pure,board,diagonal])
  refine ⟨le_antisymm bounds.2 bounds.1,u,w,?_,?_,rfl,rfl⟩
  · intro x
    refine gap_formula k ?_ rfl
    intro i
    cases i with
    | none => simp [u,strategy,candidate,diagonal]; positivity
    | some i =>
      cases i with
      | none => simp [u,strategy,candidate,diagonal]
      | some i =>
        exact mul_le_of_le_one_right (by positivity : 0 ≤ 1/((k:ℝ)+1))
          ((div_le_one h).2 h₁)
  · intro x
    refine gap_formula k ?_ rfl
    intro i
    cases i with
    | none => simp [w,strategy,candidate,diagonal]; positivity
    | some i =>
      cases i with
      | none => simp [w,strategy,candidate,diagonal]
      | some i =>
        change (k:ℝ)/(1+(k:ℝ)^2)*(1/(k:ℝ)) ≤ 1/(1+(k:ℝ)^2)
        apply le_of_eq
        field_simp

theorem five_by_five :
    gameValue (board 3) = 0 ∧ ∃ u w : Mix (Act 3),
    (∀ x, fullGap (board 3) x u = 1/4) ∧ (∀ x, fullGap (board 3) x w = 1/10) := by
  obtain ⟨v,u,w,hu,hw,_,_⟩ := diagonal_family (k:=3) (by decide)
  exact ⟨v,u,w,by norm_num at hu ⊢; exact hu,by norm_num at hw ⊢; exact hw⟩

end
end Paper01.ManuscriptMixing
