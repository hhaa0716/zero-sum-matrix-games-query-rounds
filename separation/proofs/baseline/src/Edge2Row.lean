import Edge2Tail

/-! A row state stores exactly its observed bits and its posterior probability
of being marked. No condition is imposed on the unread values of the cache. -/
namespace Edge2
open Finset
noncomputable section
variable {n : ℕ} {s q : ℝ}
structure State (n : ℕ) where
  seen : Finset (Fin n)
  cache : Row n
  rho : ℝ
def Good (a : State n) := 0 < a.rho ∧ a.rho < 1
def full (p : ℝ) (a : State n) (j : Fin n) : ℝ :=
  if j ∈ a.seen then bit (a.cache j) else p
def law (q : ℝ) (a : State n) (x : Row n) : ℝ :=
  (1-a.rho)*bits (full (1/2) a) x + a.rho*bits (full q a) x
def prior (π : ℝ) : State n := ⟨∅,fun _ => false,π⟩
def Spread (d : ℕ) (y : Vec n) :=
  ∑ j, y j = 1 ∧ ∀ S : Finset (Fin n), S.card ≤ d → ∑ j ∈ S, y j < 1/2
def Fit (s : ℝ) (y : Vec n) (x : Row n) := |pay y x - 1/2| ≤ 2*s
def fits (s : ℝ) (y : Vec n) (x : Row n) := flag (Fit s y x)

variable {a : State n}
theorem fullRegular (a : State n) {p : ℝ} (hp : Regular p) (j : Fin n) :
    Regular (full p a j) := by
  unfold full
  split
  · cases a.cache j <;> simp [bit,Regular]
  · exact hp

theorem halfReg : Regular (1/2) := by unfold Regular; norm_num
theorem lawDist (ha : Good a) (hq : Regular q) : Dist (law q a) := by
  have d0 := bitsDist fun j => (fullRegular a halfReg j).valid
  have d1 := bitsDist fun j => (fullRegular a hq j).valid
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) (d0.1 x))
      (mul_nonneg ha.1.le (d1.1 x))
  · unfold law
    rw [sum_add_distrib,← mul_sum,← mul_sum,d0.2,d1.2];ring

theorem lawE (q : ℝ) (a : State n) (f : Row n → ℝ) :
    E (law q a) f = (1-a.rho)*E (bits (full (1/2) a)) f + a.rho*E (bits (full q a)) f := by
  unfold E law
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem fitBound {r : Vec n} (hr : ∀ j, Regular (r j)) (s : ℝ) (y : Vec n) :
    E (bits r) (fits s y) ≤ 1 := by
  have h := bitsDist fun j => (hr j).valid
  exact (h.mono (fun x => flag_le (Fit s y x))).trans_eq (h.const _)

theorem failBound {r : Vec n} (hr : ∀ j, Regular (r j)) (s : ℝ) (y : Vec n)
    (sep : mean r y < 1/2-2*s ∨ 1/2+2*s < mean r y) :
    E (bits r) (fits s y) ≤ 1-1/24 := by
  have h := bitsDist fun j => (hr j).valid
  obtain ⟨upper,lower⟩ := bothSides hr y
  have disjoint (P : Row n → Prop) (prob : 1/24 ≤ E (bits r) (fun x => flag (P x)))
      (no : ∀ x, P x → ¬Fit s y x) : E (bits r) (fits s y) ≤ 1-1/24 := by
    have e (x : Row n) : fits s y x + flag (P x) ≤ 1 := by
      unfold fits
      by_cases hP : P x
      · rw [flag_no (no x hP),flag_yes hP,zero_add]
      · rw [flag_no hP,add_zero];exact flag_le _
    have ee := h.mono e
    rw [E_add,h.const] at ee
    linarith
  rcases sep with sep|sep
  · apply disjoint _ lower
    intro x hx e
    linarith [(abs_le.mp e).1]
  · apply disjoint _ upper
    intro x hx e
    linarith [(abs_le.mp e).2]

theorem mean_gap {y : Vec n} {d : ℕ} (h : Spread d y) (hs : 0 < s)
    (hd : a.seen.card ≤ d) :
    4*s < mean (full (1/2+8*s) a) y - mean (full (1/2) a) y := by
  have ht := h.2 a.seen hd
  have sum : ∑ j ∈ a.seenᶜ, y j = 1 - ∑ j ∈ a.seen, y j := by
    linarith [sum_add_sum_compl a.seen y,h.1]
  have p (j : Fin n) (hj : j ∈ a.seen) :
      y j*full (1/2+8*s) a j - y j*full (1/2) a j = 0 := by simp [full,hj]
  have c (j : Fin n) (hj : j ∈ a.seenᶜ) :
      y j*full (1/2+8*s) a j - y j*full (1/2) a j = y j*(8*s) := by
    simp only [full,if_neg (mem_compl.mp hj)]
    ring
  unfold mean
  rw [← sum_sub_distrib,← sum_add_sum_compl a.seen, sum_eq_zero p, zero_add,
    sum_congr rfl c, ← sum_mul,sum]
  nlinarith

theorem rowBound {y : Vec n} {d : ℕ} {u : ℝ} (h : Spread d y) (hs : 0 < s)
    (hs1 : s ≤ 1/32) (hd : a.seen.card ≤ d) (ha : Good a) (lo : u ≤ a.rho)
    (hi : a.rho ≤ 1/2) :
    E (law (1/2+8*s) a) (fits s y) ≤ 1-u/24 := by
  have gap := mean_gap h hs hd
  have rq : Regular (1/2+8*s) := Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  have ht := fullRegular a halfReg
  have hq := fullRegular a rq
  have non := sub_nonneg.mpr ha.2.le
  rw [lawE]
  by_cases bad : mean (full (1/2) a) y < 1/2-2*s
  · have h1 := mul_le_mul_of_nonneg_left (failBound ht s y (Or.inl bad)) non
    have h2 := mul_le_mul_of_nonneg_left (fitBound hq s y) ha.1.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (fitBound ht s y) non
    have h2 := mul_le_mul_of_nonneg_left
      (failBound hq s y (Or.inr (by linarith))) ha.1.le
    linarith

#print axioms rowBound
end
end Edge2
