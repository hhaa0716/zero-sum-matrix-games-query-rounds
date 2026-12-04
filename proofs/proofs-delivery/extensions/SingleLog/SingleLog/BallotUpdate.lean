import SingleLog.PrivateTape

/-! One step of the two-sided specialist update. Independence of the two
ballots is expressed by the uniform law on a product. Inactive specialists
contribute unchanged mass. -/
namespace Paper01.SingleLog.BallotUpdate

open Finset PrivateTape
open scoped BigOperators
noncomputable section

private theorem uniform_add {U : Type*} [Fintype U] (f g : U → ℝ) :
    uniform (fun u => f u + g u) = uniform f + uniform g := by
  simp only [uniform, sum_add_distrib, add_div]

private theorem uniform_affine {U : Type*} [Fintype U] [Nonempty U]
    (a b : ℝ) (f : U → ℝ) :
    uniform (fun u => a + b * f u) = a + b * uniform f := by
  rw [uniform_add (fun _ : U => a) (fun u => b*f u), uniform_const]
  simp only [uniform, ← mul_sum]
  ring

private theorem uniform_le_const {U : Type*} [Fintype U] [Nonempty U]
    {f : U → ℝ} {a : ℝ} (h : ∀ u, f u ≤ a) : uniform f ≤ a := by
  rw [← uniform_const (U := U) a]
  unfold uniform
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

private theorem uniform_prod_swap {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V → ℝ) :
    uniform (fun p : U × V => f p.1 p.2) = uniform (fun p : V × U => f p.2 p.1) := by
  simp only [uniform, Fintype.sum_prod_type, Fintype.card_prod]
  rw [sum_comm, Nat.mul_comm]

/-- The weights of inactive specialists are carried in `passive`. Here
`f` is the reward of each specialist against the observed opponent. -/
def afterSide {I : Type*} (active : Finset I) (w : I → ℝ) (passive η : ℝ)
    (f : I → ℝ) (selected : I) : ℝ :=
  passive + ∑ i ∈ active, w i * (1 + η * (f i - f selected))

private theorem one_side {I U : Type*} [Fintype U] [Nonempty U]
    (active : Finset I) (w f : I → ℝ) (pick : U → I) (passive η ε : ℝ)
    (mass : 0 < ∑ i ∈ active, w i) (rate : 0 ≤ η)
    (error : (∑ i ∈ active, w i * f i) / (∑ i ∈ active, w i) -
        uniform (fun u => f (pick u)) ≤ ε) :
    uniform (fun u => afterSide active w passive η f (pick u)) ≤
      passive + (∑ i ∈ active, w i) + η * ε * (∑ i ∈ active, w i) := by
  let m := ∑ i ∈ active, w i
  let g := ∑ i ∈ active, w i * f i
  have expand (u : U) : afterSide active w passive η f (pick u) =
      (passive + m + η*g) + (-(η*m)) * f (pick u) := by
    unfold afterSide
    dsimp only [m,g]
    simp_rw [show ∀ i, w i * (1 + η * (f i - f (pick u))) =
        w i + η*(w i*f i) - w i*(η*f (pick u)) by intro i; ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  simp_rw [expand]
  rw [uniform_affine _ _ (fun u => f (pick u))]
  change g / m - uniform (fun u => f (pick u)) ≤ ε at error
  have e := (div_le_iff₀ mass).mp (show g/m ≤ ε + uniform (fun u => f (pick u)) by linarith)
  change _ ≤ passive + m + η*ε*m
  nlinarith only [mul_le_mul_of_nonneg_left e rate]

/-- Two independent choices at one history. The assumptions on the two
pickers concern only the expectation of a bounded test function versus the
original active-weight distribution. Column rewards are written as one
minus the row payoff, giving exactly the column update of the paper. -/
theorem pair_drift {I J U V : Type*} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    (rows : Finset I) (cols : Finset J) (wr : I → ℝ) (wc : J → ℝ)
    (pr pc η ε : ℝ) (pickR : U → I) (pickC : V → J) (A : I → J → ℝ)
    (pay : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (mr : 0 < ∑ i ∈ rows, wr i) (mc : 0 < ∑ j ∈ cols, wc j)
    (passive : 0 ≤ pr + pc) (rate : 0 ≤ η) (eps : 0 ≤ ε)
    (rowError : ∀ f : I → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      (∑ i ∈ rows, wr i * f i) / (∑ i ∈ rows, wr i) -
        uniform (fun u => f (pickR u)) ≤ ε)
    (colError : ∀ f : J → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
      (∑ j ∈ cols, wc j * f j) / (∑ j ∈ cols, wc j) -
        uniform (fun v => f (pickC v)) ≤ ε) :
    uniform (fun p : U × V =>
      afterSide rows wr pr η (fun i => A i (pickC p.2)) (pickR p.1) +
      afterSide cols wc pc η (fun j => 1 - A (pickR p.1) j) (pickC p.2)) ≤
      (1+η*ε) * (pr + (∑ i ∈ rows, wr i) + pc + (∑ j ∈ cols, wc j)) := by
  let r (u : U) (v : V) := afterSide rows wr pr η (fun i => A i (pickC v)) (pickR u)
  let c (u : U) (v : V) := afterSide cols wc pc η (fun j => 1 - A (pickR u) j) (pickC v)
  have row (v : V) := one_side rows wr (fun i => A i (pickC v)) pickR pr η ε
    mr rate (rowError _ (fun i => pay i (pickC v)))
  have col (u : U) := one_side cols wc (fun j => 1-A (pickR u) j) pickC pc η ε
    mc rate (colError _ (fun j => by obtain ⟨h₀,h₁⟩ := pay (pickR u) j; constructor <;> linarith))
  have hr : uniform (fun p : U × V => r p.1 p.2) ≤
      pr + (∑ i ∈ rows, wr i) + η*ε*(∑ i ∈ rows, wr i) := by
    rw [uniform_prod_swap r, uniform_prod]
    exact uniform_le_const row
  have hc : uniform (fun p : U × V => c p.1 p.2) ≤
      pc + (∑ j ∈ cols, wc j) + η*ε*(∑ j ∈ cols, wc j) := by
    rw [uniform_prod]
    exact uniform_le_const col
  change uniform (fun p : U × V => r p.1 p.2 + c p.1 p.2) ≤ _
  rw [uniform_add (fun p : U × V => r p.1 p.2) (fun p : U × V => c p.1 p.2)]
  nlinarith only [hr,hc,mul_nonneg (mul_nonneg rate eps) passive]

#print axioms pair_drift
end
end Paper01.SingleLog.BallotUpdate
