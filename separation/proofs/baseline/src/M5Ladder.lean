import M5Probe
import M5Scale

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}

open Filter
open Edge2.Coarse.Stair.Boundary (shiftLog)

def blend (k : ℕ) (p y : Vec n) : Vec n :=
  ⟨fun i => (p.val i + (k+1:ℝ)*y.val i)/(k+2:ℝ),by
    constructor
    · intro i
      have := p.property.1 i
      have := y.property.1 i
      positivity
    · rw [← sum_div,sum_add_distrib,← mul_sum,p.property.2,y.property.2]
      field_simp
      ring⟩

theorem blend_mean (k : ℕ) (p y : Vec n) (f : Fin n → ℝ) :
    (k+2:ℝ)*mean (blend k p y) f = mean p f + (k+1:ℝ)*mean y f := by
  simp only [mean,blend,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp

theorem cap_one (F : Face n J) (a : Grid n J) (i : Fin n) (y : Vec n) :
    mean y (F.A a i) ≤ 1 :=
  (mean_mono y fun j => (F.unit a i j).2).trans_eq (mean_const _ _)

def Stages (n k : ℕ) (δ e : ℝ) := ∀ i < k,
    let y := logN (i+2) n
    1 ≤ y ∧ 1 ≤ log y ∧ ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ rate δ*log y ∧
    (n:ℝ)^(0.8:ℝ) + n*exp (-(m*δ^2)) ≤ e*(n/y^2)

theorem ready (hd : 0<δ) (he : 0<e) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Stages n k δ e := by
  induction k with
  | zero => exact Eventually.of_forall fun _ i hi => False.elim (by omega)
  | succ k ih =>
    filter_upwards [ih,sample hd he (k+1)] with n h v
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact h i lt
    · exact v

def narrow (n k : ℕ) (S : SetN n) := (S.card:ℝ) ≤ n/(logN (k+2) n)^2
def budget (n k : ℕ) (δ C q : ℝ) := (k:ℝ)*rate δ*n*C+q

theorem ladder [NeZero n] (F : Face n J) (p : Vec n) (z : ℝ) (I : Grid n J → Prop)
    (init : ∀ a, I a → ((leftOver univ p (F.A a) z).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ))
    (all : Prop)
    (finish : ∀ S : SetN n, (all ∨ narrow n 0 S) →
      Can r q e (fun a y => I a → Safe F S y (z+δ) a))
    (hq : 0 ≤ q) (hc : 1 ≤ C) (he : 0 < e) (hd : 0 < δ)
    (k : ℕ) (hs : Stages n k δ e) (S : SetN n)
    (last : k = 0 → all ∨ narrow n 0 S)
    (sz : k ≠ 0 → (S.card:ℝ)*logN (k+2) n ≤ n*C) :
    Can (k+r) (budget n k δ C q) ((k+1:ℝ)*e) (fun a (y : Vec n) =>
      I a → ∀ i ∈ S, (k+1:ℝ)*mean y (F.A a i) ≤ k+z+δ) := by
  have cp : 0 < C := by linarith
  have rp : 0 < rate δ := by unfold rate;positivity
  induction k generalizing S with
  | zero =>
    simpa [budget,Safe] using (finish S (last rfl))
  | succ k ih =>
    obtain ⟨hy,hl,m,hm,mu,risk⟩ := hs k (Nat.lt_succ_self _)
    let u := logN (k+2) n
    have up : 0 < u := lt_of_lt_of_le zero_lt_one hy
    have np : 0 < n := NeZero.pos n
    have dp : 0 < (n:ℝ)/u^2 := by positivity
    have cost : (S.card:ℝ)*m ≤ rate δ*n*C := by
      have use0 := sz (Nat.succ_ne_zero _)
      rw [show k+1+2=k+2+1 by omega,shiftLog] at use0
      apply (mul_le_mul_of_nonneg_left mu (Nat.cast_nonneg _)).trans
      linarith only [mul_le_mul_of_nonneg_left use0 rp.le]
    have start := probe F S p z hm dp hd cost risk
    rw [show k+1+r=1+(k+r) by omega,
      show budget n (k+1) δ C q = rate δ*n*C + budget n k δ C q by
        unfold budget;push_cast; ring,
      show ((↑(k+1):ℝ)+1)*e = e + (k+1:ℝ)*e by push_cast;ring]
    apply start.bind
    intro x
    by_cases small : narrow n k x.2
    · have b := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj)) x.2
        (fun h => Or.inr (h ▸ small)) (fun _ => by
          have v : (x.2.card:ℝ)*u^2 ≤ n := (le_div_iff₀ (by positivity)).mp small
          apply (mul_le_mul_of_nonneg_left (show u ≤ u^2 by nlinarith [show 1≤u from hy])
            (Nat.cast_nonneg x.2.card)).trans
          exact v.trans (le_mul_of_one_le_right (by positivity) hc))
      apply b.map (blend k x.1)
      intro a y f h g i hi
      rw [Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring,blend_mean]
      by_cases mem : i ∈ x.2
      · linarith only [f g i mem,cap_one F a i x.1]
      · linarith only [(h (init a g)).2 i hi mem,mul_le_mul_of_nonneg_left
          (cap_one F a i y) (by positivity : 0 ≤ (k:ℝ)+1)]
    · apply Can.trivial p (by unfold budget;positivity) (by positivity)
      intro a h g
      exact False.elim (small (h (init a g)).1)

#print axioms ladder
#print axioms ready
end
end Review.Stair
