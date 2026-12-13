import BaseT
namespace Matched.Center.Node
open Finset Real Posterior
open Unified.ComplexBound
noncomputable section

variable {n N L : ℕ} {ι : Type} [Fintype ι] {θ r H x : ℝ}
variable {S : Finset (Cell n)} {D : Node n} {i : Fin n} {v : Row n} {c : Cell n}

/-- Averaging is always over a single row of a fixed hybrid. -/
def avgMass (D : Node n) (θ : ℝ) (b : ι → ℝ) (p : Law ι) :=
  p.E (fun k => D.mass θ (b k))

def testW (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (H : ℝ)
    (S : Finset (Cell n)) (t : DT n) (b : ι → ℝ) (p : Law ι) :=
  p.E (fun k => D.test θ i v (weighted (Function.update v i (b k)) H S t) (b k))

def massW (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (H : ℝ)
    (S : Finset (Cell n)) (b : ι → ℝ) (p : Law ι) :=
  p.E (fun k => D.mass θ (b k) * cut H (charge (Function.update v i (b k)) S))

theorem testW_done (D : Node n) (scale : Scale θ r) (i : Fin n) (v : Row n) (H : ℝ)
    (S : Finset (Cell n)) (z : ℝ) (b : ι → ℝ) (p : Law ι) :
    D.testW θ i v H S (.done z) b p = z * D.massW θ i v H S b p := by
  unfold testW massW
  rw [← Law.smul]
  congr 1
  funext k
  rw [weighted,done _ scale]
  ring

theorem Ready.avgMass_nn (R : D.Ready i S) (scale : Scale θ r) (b : ι → ℝ)
    (hb : ∀ k, |b k| ≤ r/2) (p : Law ι) : 0 ≤ D.avgMass θ b p := by
  unfold avgMass Law.E
  exact sum_nonneg (fun k _ => mul_nonneg (p.nn k)
    (R.mass scale ((hb k).trans (by linarith [scale.radius]))))

theorem Ready.avgMass_split (R : D.Ready i S) (scale : Scale θ r) (hc : c ∉ S)
    (v : Row n) (b : ι → ℝ) (hb : ∀ k, |b k| ≤ r/2) (p : Law ι) :
    (D.push θ i v c 1).avgMass θ b p + (D.push θ i v c (-1)).avgMass θ b p =
      D.avgMass θ b p := by
  unfold avgMass
  rw [← Law.add]
  congr 1
  funext k
  have h := (R.pos scale ((hb k).trans (by linarith [scale.radius])) c.2).1
  rw [(R.jump hc θ (b k) v 1).massEq h, (R.jump hc θ (b k) v (-1)).massEq h]
  unfold prob
  ring

theorem avgMass_origin (n : ℕ) (θ : ℝ) (b : ι → ℝ) (p : Law ι) :
    (origin n).avgMass θ b p = 1 := by
  have e (x : ℝ) (j : Fin n) : (origin n).term θ x j = 1 := by
    simp [term,origin,y,z]
  unfold avgMass mass
  simp only [e,prod_const_one,mul_one,Law.const]
  rfl

/-- Numeric form of the cancellation theorem needed at a leaf.
    This interface keeps it independent of the tree recursion. -/
def LeafCancel (n L : ℕ) (b : ι → ℝ) (p q : Law ι) (r H : ℝ) : Prop :=
  ∀ (c : Fin n → ℝ), (∀ j, |c j| ≤ 1) →
    ∀ (h m : ℝ), 0 ≤ h → h ≤ H → 0 ≤ m → m ≤ n →
    |p.E (fun k => endpoint univ c (b k) * cut H (h + m * (b k)^2)) -
    q.E (fun k => endpoint univ c (b k) * cut H (h + m * (b k)^2))| ≤
    32*(1/2:ℝ)^L * ((endpoint univ c r + endpoint univ c (-r)) * exp (2*r^2*∑ j, (c j)^2)) +
    ((n:ℝ)*r^2/H)^4 * (p.E (fun k => endpoint univ c (b k)) + q.E (fun k => endpoint univ c (b k)))

theorem Ready.massW_bound (R : D.Ready i S) (scale : Scale θ r)
    (b : ι → ℝ) (p q : Law ι)
    (v : Row n) (h m : ℝ) (he : ∀ x, charge (Function.update v i x) S = h + m*x^2)
    (h0 : 0 ≤ h) (hh : h ≤ H) (m0 : 0 ≤ m) (mn : m ≤ n)
    (cancel : LeafCancel n L b p q r H) :
    |D.massW θ i v H S b p - D.massW θ i v H S b q| ≤
      32*(1/2:ℝ)^L * ((D.mass θ r + D.mass θ (-r)) * exp (2*r^2*∑ j, (D.slope0 θ j)^2)) +
      ((n:ℝ)*r^2/H)^4 * (D.avgMass θ b p + D.avgMass θ b q) := by
  have a (u : Law ι) :
      D.massW θ i v H S b u = D.mass θ 0 *
        u.E (fun k => endpoint univ (D.slope0 θ) (b k) * cut H (h+m*(b k)^2)) := by
    unfold massW
    rw [← Law.smul]
    congr 1
    funext k
    rw [he (b k),R.mass0 scale (b k),mul_assoc]
  have e (u : Law ι) : D.avgMass θ b u =
      D.mass θ 0 * u.E (fun k => endpoint univ (D.slope0 θ) (b k)) := by
    rw [← Law.smul]
    exact congrArg u.E (funext fun k => R.mass0 scale _)
  have h0' := R.mass scale (by simpa using scale.radius.le : |(0:ℝ)| ≤ r)
  rw [a,a,← mul_sub,abs_mul,abs_of_nonneg h0']
  refine (mul_le_mul_of_nonneg_left (cancel _ (R.coeff scale) h m h0 hh m0 mn) h0').trans ?_
  rw [e,e,R.mass0 scale r,R.mass0 scale (-r)]
  exact le_of_eq (by ring)

theorem massW_zero (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (S : Finset (Cell n))
    (b : ι → ℝ) (p : Law ι) (hH : 0 < H)
    (he : ∀ x, H ≤ charge (Function.update v i x) S) :
    D.massW θ i v H S b p = 0 := by
  unfold massW
  calc
    _ = p.E (fun _ => 0) := by
      congr 1
      funext k
      have h1 := (one_le_div hH).mpr (he (b k))
      simp [cut,max_eq_right (sub_nonpos.mpr h1)]
    _ = 0 := p.const _

end
end Matched.Center.Node