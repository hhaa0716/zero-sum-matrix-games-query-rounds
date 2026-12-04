import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-! Appendix J.2: approximations to two support functions define an expanded
game. Its lower and upper values lie within twice the approximation error of
the true saddle value. The result allows arbitrary (including infinite) head
domains; it does not need a minimax theorem for the expanded domains. -/

namespace RankCheck.J2Proxy
open Set

variable {P Q : Type*}

def Row (K : P → Q → ℝ) (Fhat : Q → ℝ) (δ : ℝ) :=
  {r : P × ℝ // r.2 ∈ Icc (-3 : ℝ) 3 ∧ ∀ q, K r.1 q + r.2 ≤ Fhat q + δ}

def Col (K : P → Q → ℝ) (Ghat : P → ℝ) (δ : ℝ) :=
  {c : Q × ℝ // c.2 ∈ Icc (-3 : ℝ) 3 ∧ ∀ p, Ghat p - δ ≤ K p c.1 + c.2}

def payoff {K : P → Q → ℝ} {Fhat : Q → ℝ} {Ghat : P → ℝ} {δ : ℝ}
    (r : Row K Fhat δ) (c : Col K Ghat δ) : ℝ :=
  K r.val.1 c.val.1 + r.val.2 + c.val.2

/-- The hypotheses about F and G only specify the two one-sided best-response
functions. Their estimates, the box, and a saddle of the unexpanded game imply
both advertised error bounds for the game computed from the estimates. -/
theorem expanded_value_bounds
    (K : P → Q → ℝ) (z : P → ℝ) (w : Q → ℝ)
    (F Fhat : Q → ℝ) (G Ghat : P → ℝ) (δ W : ℝ)
    (hz : ∀ p, z p ∈ Icc (-3 : ℝ) 3) (hw : ∀ q, w q ∈ Icc (-3 : ℝ) 3)
    (hF : ∀ q, IsLUB (range (fun p => K p q + z p)) (F q))
    (hG : ∀ p, IsGLB (range (fun q => K p q + w q)) (G p))
    (eF : ∀ q, |Fhat q - F q| ≤ δ) (eG : ∀ p, |Ghat p - G p| ≤ δ)
    (p₀ : P) (q₀ : Q)
    (rowGuarantee : ∀ q, W ≤ K p₀ q + z p₀ + w q)
    (colGuarantee : ∀ p, K p q₀ + z p + w q₀ ≤ W) :
    |(⨆ r : Row K Fhat δ, ⨅ c : Col K Ghat δ, payoff r c) - W| ≤ 2 * δ ∧
    |(⨅ c : Col K Ghat δ, ⨆ r : Row K Fhat δ, payoff r c) - W| ≤ 2 * δ := by
  have rowIn (p : P) : ∀ q, K p q + z p ≤ Fhat q + δ := by
    intro q
    linarith [(hF q).1 (mem_range_self p), (abs_le.mp (eF q)).1]
  have colIn (q : Q) : ∀ p, Ghat p - δ ≤ K p q + w q := by
    intro p
    linarith [(hG p).1 (mem_range_self q), (abs_le.mp (eG p)).2]
  let r₀ : Row K Fhat δ := ⟨(p₀, z p₀), hz p₀, rowIn p₀⟩
  let c₀ : Col K Ghat δ := ⟨(q₀, w q₀), hw q₀, colIn q₀⟩
  let _ : Nonempty (Row K Fhat δ) := ⟨r₀⟩
  let _ : Nonempty (Col K Ghat δ) := ⟨c₀⟩
  have fbound : F q₀ ≤ W - w q₀ := (hF q₀).2 (by
    rintro _ ⟨p,rfl⟩
    linarith [colGuarantee p])
  have gbound : W - z p₀ ≤ G p₀ := (hG p₀).2 (by
    rintro _ ⟨q,rfl⟩
    linarith [rowGuarantee q])
  have upper (r : Row K Fhat δ) : payoff r c₀ ≤ W + 2*δ := by
    change K r.val.1 q₀ + r.val.2 + w q₀ ≤ W + 2*δ
    linarith [r.property.2 q₀, (abs_le.mp (eF q₀)).2]
  have lower (c : Col K Ghat δ) : W - 2*δ ≤ payoff r₀ c := by
    change W - 2*δ ≤ K p₀ c.val.1 + z p₀ + c.val.2
    linarith [c.property.2 p₀, (abs_le.mp (eG p₀)).1]
  have eachBddBelow (r : Row K Fhat δ) :
      BddBelow (range (fun c : Col K Ghat δ => payoff r c)) := by
    refine ⟨Ghat r.val.1 - δ + r.val.2, ?_⟩
    rintro _ ⟨c,rfl⟩
    unfold payoff
    linarith [c.property.2 r.val.1]
  have eachBddAbove (c : Col K Ghat δ) :
      BddAbove (range (fun r : Row K Fhat δ => payoff r c)) := by
    refine ⟨Fhat c.val.1 + δ + c.val.2, ?_⟩
    rintro _ ⟨r,rfl⟩
    unfold payoff
    linarith [r.property.2 c.val.1]
  have upperInf (r : Row K Fhat δ) : (⨅ c : Col K Ghat δ, payoff r c) ≤ W+2*δ :=
    (ciInf_le (eachBddBelow r) c₀).trans (upper r)
  have lowerSup (c : Col K Ghat δ) : W-2*δ ≤ (⨆ r : Row K Fhat δ, payoff r c) :=
    (lower c).trans (le_ciSup (eachBddAbove c) r₀)
  have bdd1 : BddAbove (range (fun r : Row K Fhat δ => ⨅ c : Col K Ghat δ, payoff r c)) :=
    ⟨W+2*δ, by rintro _ ⟨r,rfl⟩; exact upperInf r⟩
  have bdd2 : BddBelow (range (fun c : Col K Ghat δ => ⨆ r : Row K Fhat δ, payoff r c)) :=
    ⟨W-2*δ, by rintro _ ⟨c,rfl⟩; exact lowerSup c⟩
  constructor
  · apply abs_le.mpr
    constructor
    · linarith [(le_ciInf lower).trans (le_ciSup bdd1 r₀)]
    · linarith [ciSup_le upperInf]
  · apply abs_le.mpr
    constructor
    · linarith [le_ciInf lowerSup]
    · linarith [(ciInf_le bdd2 c₀).trans (ciSup_le upper)]

#print axioms expanded_value_bounds

end RankCheck.J2Proxy
