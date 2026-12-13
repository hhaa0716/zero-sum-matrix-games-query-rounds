import M5Risk

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

def estimate (D : Team n) (y : Result n K) (b : Fin m → Fin K) (a : Grid n J) (i : Label n) :=
  if i ∈ D then empirical (bag b) (fun j => score (board a) (y.f j) i) - level y.z i else 0

def read (D : Team n) (y : Result n K) (b : Fin m → Fin K) :
    Plan n J 1 (Label n → ℝ) :=
  Plan.one (visited (y.f ∘ b) D) (estimate D y b) (by
    intro a c h
    funext i
    by_cases hi : i∈D
    · have e (j) : score (board a) (y.f (b j)) i = score (board c) (y.f (b j)) i :=
        score_eq _ h hi j
      simp only [estimate,emp_eq,e]
    · simp [estimate,hi])

def screen (P : Policy n J K) (D : Team n) (t : ℕ) (x : Page n K) (y : Result n K)
    (b : Fin m → Fin K) : Plan n J (1+P.batches) (Page n K) :=
  (read D y b).bind fun z =>
    let R := P.more t x y z
    ⟨R.ask,fun a => append D t x y z (R.out a),R.step,fun a c g => by rw [R.obs a c g]⟩

theorem read_cap (P : Policy n J K) (D : Team n) (t : ℕ) (x : Page n K) (y : Result n K)
    (b : Fin m → Fin K) (a : Grid n J) :
    (paid (screen P D t x y b).ask a (1+P.batches):ℝ) ≤ m*(D.card:ℝ)+P.budget := by
  simp only [screen,Plan.bind,splice_paid,Nat.cast_add]
  apply add_le_add _ (P.cap ..)
  simp only [read,Plan.one,paid,sum_range_one]
  exact_mod_cast visited_card (y.f ∘ b) D

variable [NeZero n] {D u : Team n} {a : Grid n J} {x : Page n K}
theorem batch (P : Policy n J K) (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T)
    (hj : 0<J) (hk : 0<K) (ht : t<T) (op : Staged n T K)
    (fit : x.I.S.card ≤ N) (y : Result n K) :
    RunAt (1+P.batches) (samples W T*(D.card:ℝ)+P.budget)
      (fun a => pause P T N W H D u t x a y + price W)
      (debt P T N W H D u (t+1)) := by
  let m := samples W T
  let μ := tuple m (uniform K)
  have mp := (thermal hw hp ht.le).1
  have pr : Prob μ := iid_prob (uniform_prob hk) m
  have wp : 0 < W := by linarith
  have nn : 0 ≤ price W := by unfold price; positivity
  apply RunAt.random μ pr (screen P D t x y) (read_cap P D t x y)
  intro a
  by_cases cheap : pause P T N W H D u t x a y < 1
  swap
  · apply le_trans (E_mono pr (g:=fun _ => 1) (fun _ => debt_le))
    rw [E_const pr]
    exact (le_of_not_gt cheap).trans (le_add_of_nonneg_right nn)
  unfold pause at cheap
  split at cheap
  swap
  · exact (lt_irrefl _ cheap).elim
  rename_i c
  obtain ⟨h,hy⟩ := c
  let B := board a
  let v (b : Fin m → Fin K) := (screen P D t x y b).out a
  have inc : E μ (fun b => fee W H T (t+1) D B (v b)) ≤
      fee W H T t D B x + price W := by
    apply energy_step wp hh pr D (x.v B) (fun b => (v b).v B) (h.hist.few ht.le).2
    intro i hi
    have g := dev_le hj hk a y.f i
    have pos := (h.hist.data i hi).2.1
    have posL : 0 ≤ tilt W := mul_nonneg (by norm_num) (log_nonneg hw.le)
    have l := mgf (x.v B i) hk mp (tilt W) posL (fun j => score B (y.f j) i)
      (fun j => score_ok hj a (y.f j) i) (level (center B y.f) i) g pos
    have eq (b : Fin m → Fin K) :
        (v b).v B i = update (x.v B i) (dev B y.f i)
          (empirical (bag b) (fun j => score B (y.f j) i) - level (center B y.f) i) := by
      change update _ _ (estimate D y b a i) = _
      simp only [estimate,if_pos hi,hy.1,B]
    simp only [eq]
    exact l
  have f (b : Fin m → Fin K) :
      debt P T N W H D u (t+1) a (v b) ≤ Engine.loss y.W + fee W H T (t+1) D B (v b) := by
    by_cases l : fee W H T (t+1) D B (v b)<1
    · have step : Pass P T N W H D u (t+1) a (v b) :=
        ⟨h.path.go fit y (estimate D y b a) hy,h.hist.advance hw hh hu hp hj hk ht op
          h.low hy (estimate D y b a) _,l⟩
      rw [debt,if_pos step]
      exact min_le_right _ _
    · exact debt_le.trans ((le_of_not_gt l).trans (le_add_of_nonneg_left (healthy_nn hy.2.1)))
  apply (E_mono pr f).trans
  rw [pause,if_pos (And.intro h hy),min_eq_right ((min_lt_iff.mp cheap).resolve_left
    (lt_irrefl _)).le,E_add,E_const pr,add_assoc]
  exact add_le_add le_rfl inc

#print axioms read_cap
#print axioms batch
end
end Review.Scan
