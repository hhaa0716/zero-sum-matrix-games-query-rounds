import M5Six
import M5Raw

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

open Filter BinaryReduction.WholeWindow
variable [NeZero n] {α : ℝ}

def screened (P : Policy n T K) (N : ℕ) (H : ℝ) (D init : Team n)
    (A : Board n) (o : Team n × ℕ × Page n K) :=
  Ready P T N ⌈quota n⌉₊ (Fine.W n T) H D init (grid T A) o ∧
  ((o.1.card:ℝ)+(tagged D o.2.2).card ≤ init.card + 4*quota n) ∧
  ∀ i∈D,∀ j ≤ o.2.1, tally A o.2.2.F i 0 j<8

theorem Pool.run (p : Pool n T α) (P : Policy n T (size n T))
    (N : ℕ) (D init : Team n) (kind : InputClass) :
    Solves n kind (T*rounds P) (T*per P T N (Fine.W n T) D)
      (error n) (screened P N (threshold n T α) D init) := by
  have h := seeded P N D init p.hn p.wl1 p.pos (min_le_left ..) p.ht p.ht p.kl
    p.load.1 p.load.2
  have b := h.mono le_rfl p.prob (fun _ _ v => v)
  have : 0 < (T:ℝ) := by exact_mod_cast p.ht
  have := P.nn
  have := p.np
  apply b.solve (by unfold per Engine.stageCost;positivity) kind
  intro A ha o ok
  refine ⟨ok,?_,before p.kl p.ht ha ok.2.2.1.2.2.hist ok.2.2.1.1⟩
  have v : (⌈quota n⌉₊:ℝ) < quota n+1 := Nat.ceil_lt_add_one (by linarith [p.count.1])
  have c := Nat.cast_le (α:=ℝ) |>.mpr ok.2.1
  push_cast at c
  linarith only [c,v,ok.2.2.2,p.cap.1,p.cap.2,p.count.1]

def limit (n : ℕ) := ⌊(n:ℝ)/log (2*n:ℝ)⌋₊
def fraction (n : ℕ) := 32/log n
theorem fraction_zero : Tendsto fraction atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

omit [NeZero n] in
theorem Pool.ratio (p : Pool n T α) :
    8*quota n ≤ fraction n * limit n := by
  have np := p.np
  have lp := p.lp
  have le : log (2*n:ℝ) ≤ 2*log n := by
    rw [log_mul (by norm_num) np.ne']
    linarith [p.lg, log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have lower : 0 < log (2*n:ℝ) := log_pos (by linarith [p.nr])
  have a : quota n*log n/2 ≤ n/log (2*n:ℝ) := by
    rw [show quota n*log n/2=n/(2*log n) by unfold quota;field_simp]
    exact div_le_div_of_nonneg_left np.le lower le
  have g := a.trans_lt (show (n:ℝ)/log (2*n:ℝ) < (limit n:ℝ)+1 from Nat.lt_floor_add_one _)
  unfold fraction
  rw [div_mul_eq_mul_div,le_div_iff₀ lp]
  linarith only [g,one_le_mul_of_one_le_of_one_le (by linarith [p.count.1] : 1 ≤ quota n)
    (by linarith [p.lg] : 1 ≤ log n), mul_le_mul (by linarith [p.count.1] : 4 ≤ quota n)
    p.lg (by norm_num) (by linarith [p.count.1])]

theorem lemma7 (hu : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 →
      let T := time s
      let W := Fine.W n T
      ∀ (P : Policy n T (size n T)) (N : ℕ) (D init : Team n),
      T*(samples W T*(D.card:ℝ)) ≤ 257*D.card*T^2*log W ∧
      (init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊ →
        (init.card:ℝ)+4*quota n ≤ fraction n * limit n) ∧
      ∀ kind : InputClass, Solves n kind (T*rounds P) (T*per P T N W D)
        (error n) (screened P N (threshold n T α) D init) := by
  filter_upwards [pools hu] with n g
  intro _ s hs hu' T W P N D init
  have p := g s hs hu'
  refine ⟨?_,?_,p.run P N D init⟩
  · unfold W T
    linarith only [mul_le_mul_of_nonneg_right p.sampleCost
      (by positivity : 0 ≤ (time s:ℝ)*D.card)]
  · intro h
    have np := p.np
    have c := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at c
    apply le_trans _ p.ratio
    linarith only [c,Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1-(1/2-α)/2)),
      p.count.1,p.slim]

#print axioms lemma7
#print axioms fraction_zero
end
end Review.Scan

