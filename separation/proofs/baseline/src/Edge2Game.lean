import Edge2Compile
import Edge2Coins

/-! Connection to the actual entry-query model. A paired board is binary;
any number of duplicated rows is allowed. Static geometric obligations are
isolated as probabilities under an explicitly normalized distribution. -/
namespace Edge2
open Finset MeasureTheory Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section
variable {n m d : ℕ} {s π u : ℝ}

def Balanced (s : ℝ) (B : Board m n) :=
  ∃ y : Mix (Fin n), ∀ i, |pay y.val (B i) - 1/2| ≤ s
def Diffuse (s : ℝ) (d : ℕ) (B : Board m n) :=
  ∀ y : Mix (Fin n), (∀ i, Fit s y.val (B i)) → Spread d y.val
def bad (s : ℝ) (d : ℕ) (B : Board m n) :=
  ¬(Balanced s B ∧ Diffuse s d B)

def RealBoard (A : MatrixInput n) := fun i j => (A i j:ℝ)
def Secure (s : ℝ) (A : MatrixInput n) (y : Mix (Fin n)) :=
  upper (RealBoard A) y (gameValue (RealBoard A) + s)

variable (r : Fin n → Fin m × Bool)
def addr (c : Cell n) := ((r c.1).1,c.2)
def orient (c : Cell n) (b : Bool) : ℚ :=
  if (r c.1).2 then (if b then 1 else 0) else (if b then 0 else 1)
def paired (B : Board m n) : MatrixInput n :=
  fun i j => oracle (addr r) (orient r) B (i,j)

theorem pairBinary (B : Board m n) : NearModel.Binary (paired r B) := by
  intro i j
  simp only [paired,oracle,orient,addr]
  by_cases e : (r i).2 = true <;> by_cases f : B (r i).1 j = true <;> simp [e,f]
theorem rowPay (B : Board m n) (y : Mix (Fin n)) (a : Fin n) :
    Paper01.Upper.IntervalSolver.mean y (RealBoard (paired r B) a) =
      if (r a).2 then pay y.val (B (r a).1) else 1-pay y.val (B (r a).1) := by
  have point (j : Fin n) : RealBoard (paired r B) a j =
      if (r a).2 then bit (B (r a).1 j) else 1 - bit (B (r a).1 j) := by
    cases e : (r a).2 <;> cases e' : B (r a).1 j <;>
      simp [RealBoard,paired,oracle,addr,orient,e,e',bit]
  unfold Paper01.Upper.IntervalSolver.mean pay
  cases e : (r a).2
  · simp only [point,e,Bool.false_eq_true,if_false,mul_sub,mul_one,sum_sub_distrib,
      y.property.2]
  · simp only [point,e,if_true]

theorem balancedValue {B : Board m n} (hb : Balanced s B) :
    gameValue (RealBoard (paired r B)) ≤ 1/2+s := by
  obtain ⟨y,hy⟩ := hb
  have lo : lower (RealBoard (paired r B)) y 0 := by
    intro j
    apply sum_nonneg
    intro i _
    apply mul_nonneg (y.property.1 i)
    rcases pairBinary r B i j with h|h <;> simp [RealBoard,h]
  have hi : upper (RealBoard (paired r B)) y (1/2+s) := by
    intro i
    rw [rowPay]
    obtain ⟨a,b⟩ := abs_le.mp (hy (r i).1)
    split <;> linarith
  exact (bounds_value lo hi).2

theorem decodeFit (surj : Function.Surjective r) {B : Board m n}
    (hb : Balanced s B) {y : Mix (Fin n)} (win : Secure s (paired r B) y) :
    ∀ i, Fit s y.val (B i) := by
  intro i
  obtain ⟨a,ha⟩ := surj (i,true)
  obtain ⟨b,hb'⟩ := surj (i,false)
  have h1 := win a
  have h2 := win b
  rw [rowPay,ha] at h1
  rw [rowPay,hb'] at h2
  simp only [if_true,Bool.false_eq_true,if_false] at h1 h2
  have v := balancedValue r hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pairing (hm : 0 < m) (hsz : 2*m ≤ n) :
    ∃ r : Fin n → Fin m × Bool, Function.Surjective r := by
  let : NeZero m := ⟨hm.ne'⟩
  have le : Fintype.card (Fin m × Bool) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Meets (μ : Measure Ω) (s : ℝ) (Q : ℝ) (R : ℕ) (ask : Ω → Rule (Cell n) ℚ)
    (out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)) :=
  ∀ A : MatrixInput n, NearModel.Binary A →
    let event := {w | Secure s A (out w (observe ask R A w))}
    let cost := fun w => ((addresses (observe ask R A w)).card : ℝ)
    MeasurableSet event ∧ (2/3:ℝ) ≤ μ.real event ∧ Integrable cost μ ∧ (∫ w, cost w ∂μ) ≤ Q

theorem strategyLower (hm : 0 < m) (hsz : 2*m ≤ n) (hd : 0 < d)
    (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u) (hπ : Strict π)
    (static : allowance s π u m d +
      E (priorLaw m n s π) (fun B => flag (bad s d B)) ≤ 5/12)
    {Q : ℝ} {R : ℕ} {ask : Ω → Rule (Cell n) ℚ}
    {out : Ω → Transcript (Cell n) ℚ → Mix (Fin n)} (ok : Meets μ s Q R ask out) :
    (m:ℝ)*d/8 ≤ Q := by
  obtain ⟨r,surj⟩ := pairing hm hsz
  let tr := fun B w => observe ask R (paired r B) w
  let win := fun B w => Secure s (paired r B) (out w (tr B w))
  let cost := fun B w => ((addresses (tr B w)).card:ℝ)
  have run (B : Board m n) := ok (paired r B) (pairBinary r B)
  apply privateCoins (μ:=μ) hd hs hs' hu hπ (bad s d) win cost
    (fun B => (run B).1) (fun B => (run B).2.1) (fun B => (run B).2.2.1)
    (fun B => (run B).2.2.2) _ static
  intro w
  obtain ⟨t,ht⟩ := transcriptTree (addr r) (orient r) (ask w) R (fun h => (out w h).val)
  refine ⟨t,?_,fun B => Nat.cast_le.mpr (ht B).2⟩
  intro B hw good
  have g : Balanced s B ∧ Diffuse s d B := not_not.mp good
  have fit := decodeFit r surj g.1 hw
  have a : answer B t = (out w (tr B w)).val := (ht B).1
  rw [a]
  exact ⟨g.2 _ fit,fit⟩

#print axioms strategyLower
#print axioms decodeFit
end
end Edge2
