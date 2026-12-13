import T4Draw

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

structure Book where
  u : ℝ
  m : ℝ

def score (n : ℕ) (g : Book) := g.u*√(n:ℝ)+g.m^2 + n
def add (η : ℝ) (z p l : V n) (g : Book) (a : Act n) : Book :=
  ⟨g.u + η^2 * pen z l a.2, g.m + η * err z p l a⟩
def update (η : ℝ) (z : V n) (a : Act n) (y : ℝ) := inc z a.2 (η * (y / r z a.2))
def Caps (p z : V n) (g : Book) (d : ℝ) :=
  0 ≤ g.u ∧ d ≤ phi z - E p z + g.u + g.m
theorem start (p : V n) : Caps p 0 ⟨2*√(n:ℝ),0⟩ 0 := by
  constructor
  · dsimp;positivity
  · simp only [E,Pi.zero_apply,mul_zero,sum_const_zero,sub_zero,add_zero]
    linarith [initial (n:=n)]

theorem extend {η d t : ℝ} {z p l : V n} {g : Book} (a : Act n)
    (h : Caps p z g d) (ht : t ≤ l a.1 - E p l)
    (hl : 0 ≤ l a.2) (he : 0 ≤ η) :
    Caps p (update η z a (l a.2)) (add η z p l g a) (d+η*t) := by
  have u := wp z a.2
  have h1 := drift z a.2 (mul_nonneg he (div_nonneg hl (rp z a.2).le))
  constructor
  · dsimp [add,pen];exact add_nonneg h.1 (by positivity)
  · unfold update
    rw [moved]
    dsimp [add,pen,err,b]
    linarith only [h.2,h1,mul_le_mul_of_nonneg_left ht he]

theorem safe {p z : V n} {g : Book} {d : ℝ} (hp : Prob p) (h : Caps p z g d) :
    0 ≤ score n g ∧ d*√(n:ℝ) ≤ score n g := by
  have a := h.1
  have b := upper hp z
  have k : d ≤ g.u+g.m := by linarith [h.2]
  unfold score
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right k (sqrt_nonneg (n:ℝ)),
    sq_nonneg (g.m-√(n:ℝ)),Real.sq_sqrt (np n).le,sq_nonneg g.m]

theorem step (η : ℝ) (z : V n) {p l : V n} (g : Book)
    (hp : Prob p) (hl : ∀ i, l i ∈ Set.Icc (0:ℝ) 1) :
    E (law z) (fun a => score n (add η z p l g a)) ≤ score n g + 12*η^2*n := by
  have e (a : Act n) : score n (add η z p l g a) =
      score n g + (η^2*√(n:ℝ))*pen z l a.2 +
        (2*g.m*η)*err z p l a + η^2*(err z p l a)^2 := by
    dsimp [score,add];ring
  simp only [e,E_add,E_mul,E_const (pl z),center]
  have h := mul_le_mul_of_nonneg_left (penalty z hl) (show 0 ≤ η^2*√(n:ℝ) by positivity)
  have k := mul_le_mul_of_nonneg_left (variance z hp hl) (sq_nonneg η)
  have a : η^2*√(n:ℝ)*(2*√(n:ℝ)) = 2*η^2*n := by
    rw [show η^2*√(n:ℝ)*(2*√(n:ℝ)) = 2*η^2*√(n:ℝ)^2 by ring,Real.sq_sqrt (np n).le]
  linarith

#print axioms start
#print axioms extend
#print axioms safe
#print axioms step
end
end Bandit

