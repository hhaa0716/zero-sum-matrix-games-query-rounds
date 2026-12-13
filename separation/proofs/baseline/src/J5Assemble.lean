import J5Board
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable {m h : ℕ} [NeZero k] [NeZero n] {s : ℝ}
variable (r : Rows m k h n) (d : Cols k h n) (A : Data m k (Word h))

omit [NeZero n] in
theorem zeroMean (low : ∀ i, S (A i) ≤ 0) (u : R m k h) :
    ∑ c, harm A u c ≤ 0 := by
  rcases u with i|⟨a,q⟩|⟨a,l⟩
  · simpa only [harm,scale] using low i
  · exact (zero a q).le
  · exact (cancel a l).le

theorem weak (low : ∀ i, S (A i) ≤ 0) : value (game r d A) ≤ 1/2 := by
  have a := sum_le_sum (s:=univ) (fun c _ => mincol r d A c)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at a
  simp only [← mul_sum] at a
  have b := a.trans (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    ((opt r d A).hp.1 _) (zeroMean A low (r.get i).1))
  have p : 0 < (Fintype.card (C k h):ℝ) := by positivity
  have u := nonpos_of_mul_nonpos_right b p
  linarith

theorem strong (hs : 0 < s) (small : 8192*s*k*width (Word h) ≤ √(k:ℝ))
    (i : Fin m) (large : √(k:ℝ)/512 ≤ S (A i)) :
    1/2+2*s ≤ value (game r d A) := by
  let z := A i
  let W := width (Word h)
  let g := opt r d A
  let v := 2*value (game r d A)-1
  let E (f : C k h → ℝ) := ∑ j, g.q j * f (d.get j).1
  have a : E (signal z) ≤ v := maxrow r d A (.inl i)
  have b : (∑ q, E (carrier (tune z q) q)) ≤ W*v := by
    have u := sum_le_sum (s:=univ) (fun q _ =>
      maxrow r d A (.inr (.inl (tune z q,q))))
    rw [sum_const,card_univ,nsmul_eq_mul] at u
    exact u
  have c : (∑ l, E (exchange (voice z) l)) ≤ k*v := by
    have u := sum_le_sum (s:=univ) (fun l _ =>
      maxrow r d A (.inr (.inr (voice z,l))))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    exact u
  have identity :
      (k:ℝ)*W*E (signal z) + k*(∑ q, E (carrier (tune z q) q)) +
        2*(∑ l, E (exchange (voice z) l)) = S z := by
    unfold E
    rw [sum_comm (f:=fun q j => g.q j * carrier (tune z q) q (d.get j).1),
      sum_comm (f:=fun l j => g.q j * exchange (voice z) l (d.get j).1)]
    simp only [← mul_sum,invert,transfer]
    calc
      _ = ∑ j, g.q j * S z := by
        rw [mul_sum,mul_sum (a:=(k:ℝ)),mul_sum (a:=(2:ℝ)),← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold W
        ring
      _ = _ := by rw [←sum_mul,g.hq.2,one_mul]
  have hw : 1 ≤ W := by
    unfold W width;exact_mod_cast Fintype.card_pos (α:=Word h)
  have hp : 0 < W := by linarith
  have u : S z ≤ (2*k*W+2*k)*v := by
    linarith only [identity,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (k:ℝ)*W),
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg k),c]
  have y : 4*s*(2*k*W+2*k) ≤ S z := by
    change 8192*s*k*W ≤ _ at small
    change _ ≤ S z at large
    linarith only [small,large,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ s*k by positivity)]
  have hh := NeZero.pos k
  have b := le_of_mul_le_mul_left (show (2*k*W+2*k)*(4*s) ≤ (2*k*W+2*k)*v by linarith)
    (by positivity : 0 < 2*k*W+2*k)
  unfold v at b;linarith

def construct (hs : 0 < s) (small : 8192*s*k*width (Word h) ≤ √(k:ℝ)) :
    Plan m k n (Word h) s :=
  ⟨game r d, charge r, fun i A => localize r d A i,disjoint r,
   fun A => weak r d A,fun A => strong r d A hs small⟩

#print axioms construct
end
end J5Hard