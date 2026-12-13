import M5Move
import W4Lottery

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

variable {x y : Flow n} {S : Team n} {G : ℝ}
def Near (x y : Flow n) (G : ℝ) := ∀ i, |log (y.W i)-log (x.W i)| ≤ G

theorem compare_weight (hx : Sound x) (hy : Sound y) (u : Near x y G)
    (S : Team n) (c : Cell n) :
    prodW S x.W c ≤ prodW S y.W c*exp (2*G) ∧
    prodW S y.W c ≤ prodW S x.W c*exp (2*G) := by
  have b (i) : mass S x.W i ≤ mass S y.W i*exp G ∧
      mass S y.W i ≤ mass S x.W i*exp G := by
    by_cases act : i∈S
    · simp only [mass,if_pos act]
      have px := zero_lt_one.trans_le (hx i)
      have py := zero_lt_one.trans_le (hy i)
      rw [← Real.log_le_log_iff px (mul_pos py (exp_pos _)),log_mul py.ne' (exp_pos _).ne',
          ← Real.log_le_log_iff py (mul_pos px (exp_pos _)),log_mul px.ne' (exp_pos _).ne',
          log_exp]
      constructor <;> linarith [(abs_le.mp (u i)).1,(abs_le.mp (u i)).2]
    · simp [mass,act]
  unfold prodW
  rw [two_mul,exp_add]
  constructor
  · apply (mul_le_mul (b _).1 (b _).1 (mass_ok hx S _).1
      (mul_nonneg (mass_ok hy S _).1 (exp_pos _).le)).trans_eq
    ring
  · apply (mul_le_mul (b _).2 (b _).2 (mass_ok hy S _).1
      (mul_nonneg (mass_ok hx S _).1 (exp_pos _).le)).trans_eq
    ring

variable [NeZero n]
def useCell (S : Team n) (c : Cell n) := if on S c then c else (0,0)
def base (x : Flow n) (S : Team n) (c : Cell n) := prodW S x.W c/total S x.W
def accept (x y : Flow n) (S : Team n) (G : ℝ) (c : Cell n) :=
  prodW S y.W c/(prodW S x.W c*exp (2*G))

omit [NeZero n] in
theorem positive (hx : Sound x) {c : Cell n} (hc : on S c) : 0 < prodW S x.W c := by
  simp only [prodW,mass,if_pos hc.1,if_pos hc.2]
  exact mul_pos (zero_lt_one.trans_le (hx _)) (zero_lt_one.trans_le (hx _))

theorem total_pos (hx : Sound x) (hs : ∀ b,(b,0) ∈ S) : 0 < total S x.W :=
  sum_pos' (fun i _ => prod_nn hx _ i) ⟨(0,0),mem_univ _, positive hx ⟨hs true,hs false⟩⟩

omit [NeZero n] in
theorem off (x : Flow n) {c : Cell n} (h : ¬ on S c) : prodW S x.W c = 0 := by
  unfold prodW mass
  split
  · rename_i g
    rw [if_neg (fun a => h ⟨g,a⟩),mul_zero]
  · rw [zero_mul]

theorem proposal (hx : Sound x) (hy : Sound y) (u : Near x y G) (hs : ∀ b,(b,0) ∈ S)
    (he : 0 < η) (hu : η ≤ 1/16) (h : 0<J) (a : Grid n J) (t : ℕ) :
    Prob (base x S) ∧ (∀ c,0 ≤ accept x y S G c ∧ accept x y S G c ≤ 1) ∧
    (∑ c,base x S c * accept x y S G c * cost η S (board a) t y (useCell S c) ≤ 0) ∧
    exp (-(4*G)) ≤ ∑ c,base x S c * accept x y S G c := by
  have p := total_pos hx hs
  have g := Real.exp_pos (2*G)
  have b (c) : base x S c * accept x y S G c =
      prodW S y.W c/(total S x.W*exp (2*G)) := by
    unfold base accept
    by_cases act : on S c
    · have z := positive hx act;field_simp
    · rw [off y act];simp
  refine ⟨⟨fun c => div_nonneg (prod_nn hx _ c) p.le,?_⟩,?_,?_,?_⟩
  · unfold base;rw [←sum_div];exact div_self p.ne'
  · intro c
    refine ⟨div_nonneg (prod_nn hy _ c) (mul_nonneg (prod_nn hx _ c) g.le),?_⟩
    by_cases act : on S c
    · exact (div_le_one (mul_pos (positive hx act) g)).mpr (compare_weight hx hy u S c).2
    · simp [accept,off y act]
  · apply le_trans _ (div_nonpos_of_nonpos_of_nonneg (cost_avg hy he hu h a S t) (mul_pos p g).le)
    rw [sum_div]
    apply sum_le_sum
    intro c _
    rw [b,div_mul_eq_mul_div]
    by_cases act : on S c
    · simp [useCell,act]
    · simp [off y act]
  · have m := sum_le_sum (s:=univ) fun c _ => (compare_weight hx hy u S c).1
    rw [← sum_mul] at m
    simp only [b,←sum_div]
    rw [exp_neg,show 4*G=2*G+2*G by ring,exp_add,← one_div,
      div_le_div_iff₀ (mul_pos g g) (mul_pos p g)]
    unfold total
    linarith only [mul_le_mul_of_nonneg_right m g.le]

#print axioms proposal
end
end Review.Engine
