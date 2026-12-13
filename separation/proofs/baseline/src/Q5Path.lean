import Q5Action
import S3Decode
import Z3Terminal
import Batch2Samples

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k : ℕ} {X Y I : Type} {q e q' e' : ℝ}

abbrev Path (n M : ℕ) := Fin M → Cell n

def uniform (M : ℕ) (_ : Fin M) : ℝ := (M:ℝ)⁻¹
theorem uniform_prob (hM : 0 < M) : Prob (uniform M) := by
  refine ⟨fun _ => by unfold uniform;positivity,?_⟩
  unfold uniform
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem uniform_sum (f : Fin M → ℝ) : E (uniform M) f = (∑ i,f i)/M := by
  simp only [E,uniform,←mul_sum,div_eq_inv_mul]

def score (A : Board n) (c : Cell n) (i : Label n) :=
  if i.1 then Thin.play A (Thin.hit c i) else 1-Thin.play A (Thin.hit c i)

def level (z : ℝ) (i : Label n) := if i.1 then z else 1-z
def center (A : Board n) (f : Path n M) := E (uniform M) (fun t => Thin.play A (f t))
def dev (A : Board n) (f : Path n M) (i : Label n) :=
  E (uniform M) (fun t => score A (f t) i) - level (center A f) i

theorem play_ok (hJ : 0 < J) (a : Grid n J) (c : Cell n) :
    Thin.play (board a) c ∈ Set.Icc (0:ℝ) 1 := by
  change ((board a c:ℚ):ℝ) ∈ _
  unfold board
  simp only [Rat.cast_div,Rat.cast_natCast,Set.mem_Icc]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (a c).isLt))⟩

theorem score_ok (hJ : 0 < J) (a : Grid n J) (c : Cell n) (i : Label n) :
    score (board a) c i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := play_ok hJ a (Thin.hit c i)
  unfold score
  split
  · exact ⟨h,h'⟩
  exact ⟨by linarith,by linarith⟩

theorem avg_ok {p f : Fin M → ℝ} (hp : Prob p) (h : ∀ j,f j ∈ Set.Icc (0:ℝ) 1) :
    E p f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨E_nn hp (fun j => (h j).1),(E_mono hp (g:=fun _ => 1) (fun j => (h j).2)).trans_eq
    (E_const hp 1)⟩

theorem dev_le (hJ : 0 < J) (hM : 0 < M) (a : Grid n J) (f : Path n M) (i : Label n) :
    dev (board a) f i ≤ 1 := by
  have z : center (board a) f ∈ Set.Icc (0:ℝ) 1 :=
    avg_ok (uniform_prob hM) (fun _ => play_ok hJ _ _)
  apply sub_le_self _ (show 0 ≤ level (center (board a) f) i by
    unfold level;split;exact z.1;exact sub_nonneg.mpr z.2) |>.trans
  exact (avg_ok (uniform_prob hM) (fun _ => score_ok hJ _ _ _)).2

theorem row_dev (A : Board n) (f : Path n M) (i : Fin n) :
    dev A f (true,i) = E (uniform M) (fun t => realGame A i (f t).2) - center A f := rfl

theorem col_dev (hM : 0 < M) (A : Board n) (f : Path n M) (j : Fin n) :
    dev A f (false,j) = center A f - E (uniform M) (fun t => realGame A (f t).1 j) := by
  change E (uniform M) (fun t => 1-realGame A (f t).1 j) - (1-center A f) = _
  rw [E_sub,E_const (uniform_prob hM)]
  ring

def visited (f : Path n M) (u : Finset (Label n)) :=
  (univ ×ˢ u).image (fun z => Thin.hit (f z.1) z.2)

theorem visited_card (f : Path n M) (u : Finset (Label n)) :
    (visited f u).card ≤ M*u.card := by
  unfold visited
  exact card_image_le.trans (by rw [card_product,card_univ,Fintype.card_fin])

theorem score_eq {a b : Grid n J} (f : Path n M) {u : Finset (Label n)}
    (h : ∀ c ∈ visited f u, board a c = board b c) {i : Label n} (hi : i ∈ u)
    (t : Fin M) : score (board a) (f t) i = score (board b) (f t) i := by
  have e := h _ (mem_image_of_mem (fun z : Fin M × Label n => Thin.hit (f z.1) z.2)
    (show (t,i) ∈ (univ ×ˢ u) from mem_product.mpr ⟨mem_univ _,hi⟩))
  change board a (Thin.hit (f t) i) = board b (Thin.hit (f t) i) at e
  have l : Thin.play (board a) (Thin.hit (f t) i) =
      Thin.play (board b) (Thin.hit (f t) i) := congrArg Rat.cast e
  rw [score,score,l]

theorem dev_eq {a b : Grid n J} (f : Path n M)
    (h : ∀ c ∈ visited f univ, board a c = board b c) (i : Label n) :
    dev (board a) f i = dev (board b) f i := by
  have same (t : Fin M) : Thin.play (board a) (f t) = Thin.play (board b) (f t) :=
    score_eq f h (mem_univ (true,(f t).1)) t
  simp only [dev,center,same,score_eq f h (mem_univ i)]

#print axioms dev_eq
#print axioms dev_le
#print axioms visited_card
end
end Review

