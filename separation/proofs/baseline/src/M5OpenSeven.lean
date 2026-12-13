import M5OSeed
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

open Filter
variable {α : ℝ}

def failure (n : ℕ) := 4100/log n
theorem failure_zero : Tendsto failure atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

omit [NeZero n] in
theorem high (p : Pool n T α) :
    1/(n:ℝ)+reserve n (size n T) T (Fine.W n T)+T*(1/n) ≤ failure n := by
  have a := p.np
  have b := p.lp
  have c : log n ≤ (n:ℝ)^((1:ℝ)/2) :=
    (show log n ≤ (n:ℝ)^((1:ℝ)/80) by linarith [p.high]).trans
      (rpow_le_rpow_of_exponent_le p.nr (by norm_num))
  have d := mul_le_mul p.upperT c b.le (by positivity)
  rw [mul_assoc,←rpow_add a,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one] at d
  apply (add_le_add p.prob le_rfl).trans
  unfold failure
  field_simp
  linarith

theorem room (p : Pool n T α) (D init : Team n)
    (small : init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊)
    (b : Fin ⌈quota n⌉₊ → Label n) (x : Page n (size n T)) (A : Board n)
    (h : passed T t (Fine.W n T) (threshold n T α) D (addSeed init b) A x) :
    ((addSeed init b).card:ℝ)+(tagged D x).card ≤ fraction n * limit n := by
  apply le_trans _ p.ratio
  have np := p.np
  have v : (⌈quota n⌉₊:ℝ) < quota n+1 := Nat.ceil_lt_add_one (by linarith [p.count.1])
  have l := Nat.cast_le (α:=ℝ) |>.mpr small
  have u := Nat.cast_le (α:=ℝ) |>.mpr (add_ok init b).2.2
  push_cast at u l
  linarith only [l,u,v,Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1-(1/2-α)/2)),
    p.slim,p.count.1,p.cap.1,p.cap.2,h.2.1]

theorem lemma7_open (hu : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 →
      let T := time s
      let W := Fine.W n T
      let K := size n T
      let H := threshold n T α
      let m := ⌈quota n⌉₊
      ∃ C : chooser n T K (limit n), ∀ (D init : Team n),
        T*(samples W T*(D.card:ℝ)) ≤ 257*D.card*T^2*log W ∧
        (∀ (Y : Type) (R : External Y n T K W) (A : Board n),
          (∀ c,A c∈Set.Icc (0:ℚ) 1) → ∀ (y : (Fin m → Label n) → Y),
          E (tuple m (lawLabel n)) (fun b =>
            fail C R H D (addSeed init b) A T 0 (fresh (addSeed init b) K) (y b)) ≤ failure n) ∧
        (init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊ →
          ∀ (b : Fin m → Label n) (x : Page n K) (A : Board n) (t : ℕ),
            passed T t W H D (addSeed init b) A x →
            ((addSeed init b).card:ℝ)+(tagged D x).card ≤ fraction n * limit n) := by
  filter_upwards [pools hu] with n g
  intro _ s hs su T W K H m
  have p := g s hs su
  refine ⟨build p.load.1 _,?_⟩
  intro D init
  refine ⟨?_,?_,fun small b x A _ h => room p D init small b x A h⟩
  · unfold W T
    linarith only [mul_le_mul_of_nonneg_right p.sampleCost
      (by positivity : 0 ≤ (time s:ℝ)*D.card)]
  · intro Y R A ha y
    exact (guarantee p.wl1 p.pos (min_le_left ..) p.ht p.kl p.hn p.load.1
      (seed_risk (by linarith [p.lg]) p.nr p.ht p.kl p.seed_money)
      _ R D init A ha y).trans (high p)

#print axioms lemma7_open
#print axioms failure_zero
end OpenRule
end
end Review.Scan

