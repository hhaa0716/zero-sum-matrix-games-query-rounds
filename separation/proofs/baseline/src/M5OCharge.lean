import M5Open
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

variable {D u : Team n} {a : Grid n T} {x : Page n K}

omit [NeZero n] in
theorem one : credit T t W H D u a x ≤ 1 := by unfold credit;split <;> simp

theorem charge (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T)
    (hk : 0<K) (ht : t<T) (op : Staged n T K)
    (h : History T t H D u (board a) x)
    (cheap : fee W H T t D (board a) x < 1)
    (P : Model n T K) (ext : Draw T K W → Team n) :
    E (tuple (samples W T) (uniform K)) (fun b =>
      credit T (t+1) W H D u a (plus D t x P b a (ext b))) ≤
      risk t x.I P a + fee W H T t D (board a) x + price W := by
  let m := samples W T
  let μ := tuple m (uniform K)
  have mp := (thermal hw hp ht.le).1
  have pr : Prob μ := iid_prob (uniform_prob hk) m
  have wp : 0 < W := by linarith
  have nn : 0 ≤ price W := by unfold price; positivity
  let y := P.out a
  let B := board a
  let v (b : Fin m → Fin K) := plus D t x P b a (ext b)
  unfold risk
  split
  swap
  · apply le_trans (E_mono pr (g:=fun _ => 1) (fun _ => one))
    rw [E_const pr]
    exact (le_add_of_nonneg_right (energy_nn wp hh _ _ _ _)).trans (le_add_of_nonneg_right nn)
  rename_i hy
  change Cert T t x.I a y at hy
  have inc : E μ (fun b => fee W H T (t+1) D B (v b)) ≤
      fee W H T t D B x + price W := by
    apply energy_step wp hh pr D (x.v B) (fun b => (v b).v B) (h.few ht.le).2
    intro i hi
    have g := dev_le hp hk a y.f i
    have pos := (h.data i hi).2.1
    have posL : 0 ≤ tilt W := mul_nonneg (by norm_num) (log_nonneg hw.le)
    have l := mgf (x.v B i) hk mp (tilt W) posL (fun j => score B (y.f j) i)
      (fun j => score_ok hp a (y.f j) i) (level (center B y.f) i) g pos
    have eq (b : Fin m → Fin K) :
        (v b).v B i = update (x.v B i) (dev B y.f i)
          (empirical (bag b) (fun j => score B (y.f j) i) - level (center B y.f) i) := by
      change update _ _ (estimate D y b a i) = _
      simp only [estimate,if_pos hi,hy.1,B]
      rfl
    simp only [eq]
    exact l

  have f (b : Fin m → Fin K) :
      credit T (t+1) W H D u a (v b) ≤ Engine.loss y.W + fee W H T (t+1) D B (v b) := by
    have hist : History T (t+1) H D u B (v b) :=
      h.advance hw hh hu hp hp hk ht op cheap hy (estimate D y b a) _
    rw [credit,if_pos hist]
    exact min_le_right _ _
  apply (E_mono pr f).trans
  rw [E_add,E_const pr,add_assoc]
  exact add_le_add le_rfl inc

theorem tip (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (hk : 0<K)
    (ht : t≤T) {A : Board n} (ha : ∀ c,A c∈Set.Icc (0:ℚ) 1) :
    mark (¬passed T t W H D u A x) ≤ credit T t W H D u (grid T A) x := by
  unfold credit
  split
  · rename_i h
    have wp : 0<W := by linarith
    have z := healthy_nn h.seen.weight
    refine le_min (by unfold mark;split <;>simp) ?_
    by_cases c : fee W H T t D (board (grid T A)) x < 1
    · have r : passed T t W H D u A x :=
        ⟨h,(h.protect ht hw hh hu hp c).1,before hk hp ha h ht⟩
      simp only [mark,not_not.mpr r,if_false]
      exact add_nonneg z (energy_nn wp hh _ _ _ _)
    · exact (show mark (¬passed T t W H D u A x)≤1 by unfold mark;split <;>simp).trans
        ((le_of_not_gt c).trans (le_add_of_nonneg_left z))
  · unfold mark;split <;>simp

#print axioms charge
#print axioms tip
end OpenRule
end
end Review.Scan

