import J5Tilt

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

open Unified.ComplexBound Unified.Mixture
variable {L : ℕ} {s B ε : ℝ}

namespace Node
variable {D : Node n}

theorem Ready.leaf (R : D.Ready i S) (H : Scale θ r) (P : Pair L s B ε)
    (hs : 0 < s) (radius : r = 2*B*s) (q : ℕ) :
    |P.weak.E (fun k => D.mass θ (P.b k)) - P.strong.E (fun k => D.mass θ (P.b k))| ≤
      2*(1/2:ℝ)^L * (D.cap θ r r q + D.cap θ r (-r) q) := by
  obtain ⟨z,hz⟩ := real_tail univ (D.slope0 θ) H.radius (by linarith [H.short])
    (fun j _ => R.coeff H j) le_rfl L
  have h := cancel univ P.b P.p P.q L (endpoint univ (D.slope0 θ))
    (fun j _ => P.nonnegP j) (fun j _ => P.nonnegQ j)
    P.normP P.normQ P.matched ⟨z,fun j _ => hz (P.b j) (P.bound hs radius j)⟩
  have eq (p : Law (Idx L)) :
      p.E (fun k => D.mass θ (P.b k)) =
        D.mass θ 0 * p.E (fun k => endpoint univ (D.slope0 θ) (P.b k)) := by
    rw [← Law.smul]
    exact congrArg p.E (funext fun k => R.mass0 H _)
  have h0 := R.mass H (by simpa using H.radius.le : |(0:ℝ)| ≤ r)
  rw [eq,eq,← mul_sub,abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left h h0).trans ?_
  have h₁ := R.tail H (abs_of_pos H.radius).le q
  have h₂ := R.tail H (by rw [abs_neg,abs_of_pos H.radius] : |-r| ≤ r) q
  rw [R.mass0 H r] at h₁
  rw [R.mass0 H (-r)] at h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2*(1/2:ℝ)^L))
  exact le_of_eq (by ring)

def test (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (t : DT n) (x : ℝ) :=
  (marks n θ).E (fun a => D.raw θ x a * (bits θ (Function.update v i x) a).E (eval t))

theorem done (D : Node n) (H : Scale θ r) (i : Fin n) (v : Row n) (x z : ℝ) :
    D.test θ i v (.done z) x = z * D.mass θ x := by
  rw [← averaged D H,← Law.smul]
  unfold test
  congr 1
  funext a
  simp only [eval,Law.const,mul_comm]

theorem Ready.split (R : D.Ready i S) (H : Scale θ r) (hv : ∀ j, |v j| ≤ r) (hx : |x| ≤ r)
    {l t : DT n} (hc : c ∉ S) (hl : Ok (insert c S) q l) (ht : Ok (insert c S) q t) :
    D.test θ i v (.read c l t) x =
      (D.push θ i v c 1).test θ i v l x + (D.push θ i v c (-1)).test θ i v t x := by
  unfold test
  rw [← Law.add]
  congr 1
  funext a
  rw [branch H a hl ht (updated hv hx i c.1),
    (R.jump hc θ x v 1).rawEq a, (R.jump hc θ x v (-1)).rawEq a]
  unfold probBit
  cases a c.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

def mix (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (t : DT n)
    (P : Pair L s B ε) (p : Law (Idx L)) :=
  p.E (fun k => D.test θ i v t (P.b k))

theorem estimate {t : DT n} (ok : Ok S q t)
    (R : D.Ready i S) (H : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (P : Pair L s B ε) (hs : 0 < s) (radius : r = 2*B*s) :
    |D.mix θ i v t P P.weak - D.mix θ i v t P P.strong| ≤
      2*(1/2:ℝ)^L * (D.cap θ r r q + D.cap θ r (-r) q) := by
  induction ok generalizing D with
  | @done S q z hz =>
    simp only [mix,done _ H,Law.smul,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (R.leaf H P hs radius q)
  | @read S q c l t hc hl ht il it =>
    have e (p : Law (Idx L)) : D.mix θ i v (.read c l t) P p =
        (D.push θ i v c 1).mix θ i v l P p + (D.push θ i v c (-1)).mix θ i v t P p := by
      unfold mix
      rw [← Law.add];congr 1
      funext k
      exact R.split H hv ((P.bound hs radius k).trans (by linarith [H.radius])) hc hl ht
    have ae := il (R.pushOK H hv c (abs_one : |(1:ℝ)| = 1))
    have be := it (R.pushOK H hv c (by simp : |(-1:ℝ)| = 1))
    rw [e,e,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ae be).trans ?_)
    rw [← mul_add,add_add_add_comm]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (R.capStep H (abs_of_pos H.radius).le hc hv q)
        (R.capStep H (by rw [abs_neg,abs_of_pos H.radius] : |-r| ≤ r) hc hv q)) (by positivity)

#print axioms estimate
end Node
end
end Matched.Center