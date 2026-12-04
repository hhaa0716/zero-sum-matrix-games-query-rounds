import TightMWBasic

namespace Paper01.TightMW
noncomputable section
open Finset
variable {n : ℕ}

private def bit (A : Board n) (i j : Fin n) : ℝ := if A i j then 1 else 0

private theorem w_next (A : Board n) (η : ℝ) (h : Hist n) (i j k : Fin n) :
    w A η ((i,j)::h) k = w A η h k * (1+η*bit A k j) := by
  simp only [w, rowScore_cons, bit]
  split <;> simp [pow_succ]

private theorem z_next (A : Board n) (η : ℝ) (h : Hist n) (i j k : Fin n) :
    z A η ((i,j)::h) k = z A η h k * (1+η*(1-bit A i k)) := by
  simp only [z, colScore_cons, bit]
  split <;> simp [pow_succ]

private theorem ws_next (A : Board n) (η : ℝ) (h : Hist n) (i j : Fin n) :
    ws A η ((i,j)::h) = ∑ k, w A η h k * (1+η*bit A k j) :=
  Finset.sum_congr rfl (fun k _ => w_next A η h i j k)

private theorem zs_next (A : Board n) (η : ℝ) (h : Hist n) (i j : Fin n) :
    zs A η ((i,j)::h) = ∑ k, z A η h k * (1+η*(1-bit A i k)) :=
  Finset.sum_congr rfl (fun k _ => z_next A η h i j k)

private theorem factor (p q a b : Fin n → ℝ) :
    ∑ i, p i * (∑ j, q j * (a j * b i)) =
      (∑ j, q j * a j) * (∑ i, p i * b i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem step_phi_le [NeZero n] (A : Board n) {η : ℝ} (he : 0 ≤ η) (h : Hist n) :
    step A η h (phi A η) ≤ (1+η/2)^2 * phi A η h := by
  let wr := w A η h
  let zc := z A η h
  let U : Fin n → ℝ := fun j => ∑ i, wr i * (1+η*bit A i j)
  let V : Fin n → ℝ := fun i => ∑ j, zc j * (1+η*(1-bit A i j))
  let X := ∑ j, zc j * U j
  let Y := ∑ i, wr i * V i
  let W := ws A η h
  let Z := zs A η h
  have wpos : 0 < W := ws_pos A he h
  have zpos : 0 < Z := zs_pos A he h
  have xy : X+Y=(2+η)*(W*Z) := by
    dsimp only [X,Y,U,V,W,Z,ws,zs,wr,zc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm (f := fun j i => z A η h j * (w A η h i * (1 + η * bit A i j)))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have next : step A η h (phi A η) = (X/Z)*(Y/W) := by
    change (∑ i, rowP A η h i * ∑ j, colP A η h j * (ws A η ((i,j)::h) * zs A η ((i,j)::h))) = _
    simp only [ws_next,zs_next]
    change (∑ i, rowP A η h i * ∑ j, colP A η h j * (U j * V i)) = _
    rw [factor]
    congr 1
    · dsimp only [X,colP,zc,Z]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · dsimp only [Y,rowP,wr,W]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
  rw [next]
  change (X / Z) * (Y / W) ≤ (1+η/2)^2 * (W*Z)
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos zpos wpos)]
  have aux : 4*(X*Y) ≤ (X+Y)^2 := by nlinarith [sq_nonneg (X-Y)]
  rw [xy] at aux
  nlinarith only [aux]

private theorem step_mono [NeZero n] (A : Board n) {η : ℝ} (he : 0≤η) (h : Hist n)
    {f g : Hist n → ℝ} (hs : ∀ h', f h' ≤ g h') : step A η h f ≤ step A η h g := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (rowP_pos A he h i).le
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hs _) (colP_pos A he h j).le

private theorem step_scale (A : Board n) (η : ℝ) (h : Hist n) (c : ℝ) (f : Hist n → ℝ) :
    step A η h (fun h' => c*f h') = c*step A η h f := by
  simp only [step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ev_phi_le [NeZero n] (A : Board n) {η : ℝ} (he : 0≤η) (T : ℕ) (h : Hist n) :
    ev A η T h (phi A η) ≤ (1+η/2)^(2*T)*phi A η h := by
  induction T generalizing h with
  | zero => simp [ev]
  | succ t ih =>
    rw [ev]
    calc
      _ ≤ step A η h (fun h' => (1+η/2)^(2*t) * phi A η h') := step_mono A he h ih
      _ = (1+η/2)^(2*t) * step A η h (phi A η) := step_scale _ _ _ _ _
      _ ≤ (1+η/2)^(2*t) * ((1+η/2)^2*phi A η h) :=
        mul_le_mul_of_nonneg_left (step_phi_le A he h) (by positivity)
      _ = _ := by rw [Nat.mul_succ,pow_add]; ring

@[simp] theorem phi_empty (A : Board n) (η : ℝ) : phi A η [] = (n:ℝ)^2 := by
  simp [phi,ws,zs,w,z,rowScore,colScore,pow_two]

#print axioms ev_phi_le
end
end Paper01.TightMW
