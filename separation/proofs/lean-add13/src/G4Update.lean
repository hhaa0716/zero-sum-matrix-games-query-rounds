import G4Sign

/-! Normalized multiplicative updates for both players.  Each denominator
uses only the observed payoff vector and the current strategy. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.Upper.IntervalSolver Complexity Batch2 Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Actions n} {η : ℝ} {u v : Fin n → ℝ}

def Interior (p : Actions n) := ∀ i, 0 < p.1.val i ∧ 0 < p.2.val i

theorem uniform_start (n : ℕ) [NeZero n] :
    ∃ p : Actions n, Interior p ∧ ∀ i j, (p.1.val i * p.2.val j)⁻¹ = (n:ℝ)^2 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let x : Mix (Fin n) := ⟨fun _ => (n:ℝ)⁻¹,fun _ => by dsimp; positivity,by
    simp [hn.ne']⟩
  refine ⟨(x,x), fun i => ⟨inv_pos.mpr hn,inv_pos.mpr hn⟩,?_⟩
  intro i j
  simp [x,sq]

namespace Tilt

def adjust (x : Mix (Fin n)) (γ : ℝ) (g : Fin n → ℝ) : Mix (Fin n) :=
  let y := fun i => x.val i * (1 + γ*g i) / (1 + γ * E x.val g)
  if h : y ∈ stdSimplex ℝ (Fin n) then ⟨y,h⟩ else x

theorem mean_bound (x : Mix (Fin n)) {g : Fin n → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    |E x.val g| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact (E_const x.property (-1)).symm.le.trans
      (E_mono x.property (fun i => (abs_le.mp (hg i)).1))
  · exact (E_mono x.property (fun i => (abs_le.mp (hg i)).2)).trans (E_const x.property 1).le

theorem factor {γ t : ℝ} (he : |γ| ≤ 1/16) (ht : |t| ≤ 1) :
    0 < 1 + γ*t := by
  have h : |γ*t| ≤ 1/16 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by simpa using he)
  linarith [(abs_le.mp h).1]

theorem adjust_eq (x : Mix (Fin n)) {γ : ℝ} (he : |γ| ≤ 1/16)
    {g : Fin n → ℝ} (hg : ∀ i, |g i| ≤ 1) (i : Fin n) :
    (adjust x γ g).val i = x.val i * (1 + γ*g i) / (1 + γ * E x.val g) := by
  have hd := factor he (mean_bound x hg)
  have valid : (fun k => x.val k * (1 + γ*g k) / (1 + γ * E x.val g))
      ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun k => div_nonneg (mul_nonneg (x.property.1 k)
      (factor he (hg k)).le) hd.le,?_⟩
    rw [← sum_div]
    change E x.val (fun k => 1 + γ*g k) / _ = _
    rw [E_add,E_const x.property,E_mul,div_self hd.ne']
  simp only [adjust,dif_pos valid]

theorem adjust_pos (x : Mix (Fin n)) {γ : ℝ} (he : |γ| ≤ 1/16)
    {g : Fin n → ℝ} (hg : ∀ i, |g i| ≤ 1) {i : Fin n} (hi : 0 < x.val i) :
    0 < (adjust x γ g).val i := by
  rw [adjust_eq x he hg]
  exact div_pos (mul_pos hi (factor he (hg i))) (factor he (mean_bound x hg))

theorem inv_aux {a b c d : ℝ} (he : 0 < η) (hs : η ≤ 1/16)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    (1-η*c)*(1+η*d) ≤ (1-η*a)*(1+η*b)*(1+η*(a-c+d-b)+64*η^2) := by
  let D := (1-η*a)*(1+η*b)
  let z := a-c+d-b
  have prod {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |η^2*(x*y)| ≤ η^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (mul_le_one₀ hx (abs_nonneg _) hy)
  have dz : |z| ≤ 4 := by
    unfold z
    rw [abs_le] at *
    constructor <;> linarith
  have bound : |D-1| ≤ 3*η := by
    have ab := abs_le.mp (prod ha hb)
    have x := abs_le.mp ha
    have y := abs_le.mp hb
    have r := mul_le_mul_of_nonneg_left x.1 he.le
    have s := mul_le_mul_of_nonneg_left x.2 he.le
    have t := mul_le_mul_of_nonneg_left y.1 he.le
    have w := mul_le_mul_of_nonneg_left y.2 he.le
    unfold D
    rw [abs_le]
    constructor <;> linarith only [r,s,t,w,ab,mul_le_mul_of_nonneg_left hs he.le,he]
  have lower : 1/2 ≤ D := by linarith [(abs_le.mp bound).1]
  have diff : (1-η*c)*(1+η*d) ≤ D + η*z + 2*η^2 := by
    unfold D z
    linarith only [(abs_le.mp (prod ha hb)).2,(abs_le.mp (prod hc hd)).1]
  have err : |η*z*(D-1)| ≤ 12*η^2 := by
    rw [abs_mul,abs_mul,abs_of_pos he]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left dz he.le) bound
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change _ ≤ D*(1+η*z+64*η^2)
  linarith only [diff,(abs_le.mp err).1,
    mul_le_mul_of_nonneg_left lower (sq_nonneg η),sq_nonneg η]
end Tilt

def update (p : Actions n) (η : ℝ) (u v : Fin n → ℝ) : Actions n :=
  (Tilt.adjust p.1 (-η) u, Tilt.adjust p.2 η v)

theorem update_pos (hp : Interior p) (he : 0 < η) (hs : η ≤ 1/16)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) : Interior (update p η u v) := by
  have h : |η| ≤ 1/16 := by rwa [abs_of_pos he]
  intro i
  exact ⟨Tilt.adjust_pos p.1 (by rwa [abs_neg] : |-η| ≤ 1/16) hu (hp i).1,
    Tilt.adjust_pos p.2 h hv (hp i).2⟩

theorem update_inv (hp : Interior p) (he : 0 < η) (hs : η ≤ 1/16)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (i j : Fin n) :
    ((update p η u v).1.val i * (update p η u v).2.val j)⁻¹ ≤
    (p.1.val i * p.2.val j)⁻¹ *
      (1 + η * (u i - E p.1.val u + E p.2.val v - v j) + 64*η^2) := by
  have h : |η| ≤ 1/16 := by rwa [abs_of_pos he]
  have h' : |-η| ≤ 1/16 := by rwa [abs_neg]
  have hr : 0 < 1 - η*u i := by simpa only [neg_mul,← sub_eq_add_neg] using Tilt.factor h' (hu i)
  have hc := Tilt.factor h (hv j)
  have pi := (hp i).1
  have pj := (hp j).2
  simp only [update,Tilt.adjust_eq p.1 h' hu,Tilt.adjust_eq p.2 h hv,neg_mul,← sub_eq_add_neg]
  rw [div_mul_div_comm,inv_div,inv_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have e := Tilt.inv_aux he hs (hu i) (hv j) (Tilt.mean_bound p.1 hu) (Tilt.mean_bound p.2 hv)
  exact (mul_le_mul_of_nonneg_right e (mul_pos pi pj).le).trans_eq (by ring)

#print axioms uniform_start
#print axioms update_pos
#print axioms update_inv
end
end Review.Manuscript.Observed
