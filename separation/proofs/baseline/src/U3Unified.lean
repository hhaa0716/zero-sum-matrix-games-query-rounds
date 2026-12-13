import U3Choice
import B6Polynomial

/-! Query counts for every precision and both prescribed input classes.
The upper certificate is a finite randomized first-read protocol with
a pathwise budget, even though the converse allows expected cost. -/
namespace Thin
open Complexity RangeProof Filter Real BinaryReduction.WholeWindow
noncomputable section

theorem pathwise
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s),
      0<s → ∀ D, Exact n D s M (4096*n*P.p*M)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ D s, 0<s → s<1 →
      ∃ R : ℕ, Exact n D s R (4000000000000000 * RangeProof.F n s) := by
  obtain ⟨_,_,small⟩ := polynomial (β:=1/100) (by norm_num) (by norm_num)
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small,lim.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    eventually_ge_atTop (1:ℕ)] with n sm logn hn
  intro nz D s hs hs'
  rcases le_total s ((n:ℝ)^(-(1:ℝ)/100)) with l|l
  · rw [show -(1:ℝ)/100 = -(1/100) by ring] at l
    obtain ⟨R,y,_,_⟩ := (sm unrestricted standard D .both (Or.inr rfl) s hs l).2
    refine ⟨R,y.more ?_⟩
    exact le_of_eq (by ring)
  obtain ⟨M,P,cap⟩ := chosen (by exact_mod_cast hn) logn hs hs' l
  have nn : 0 ≤ RangeProof.F n s := by
    have a : 0 ≤ RangeProof.D n s := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  exact ⟨M,(hyp P hs D).more (cap.trans (mul_le_mul_of_nonneg_right (by norm_num) nn))⟩

theorem unified
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s),
      0<s → ∀ D, Exact n D s M (4096*n*P.p*M))
    {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) → ∀ s, 0<s → s≤s0 →
      (c*RangeProof.F n s ≤ optimum P n D t s ∧
       optimum P n D t s ≤ 4000000000000000*RangeProof.F n s) ∧
      ∃ R : ℕ, Exact n D s R (4000000000000000*RangeProof.F n s) := by
  obtain ⟨c,hc,lo⟩ := strategy_lower.{0} h0 h1
  refine ⟨c,hc,?_⟩
  filter_upwards [lo,pathwise hyp] with n low full
  intro nz P h D t ht s hs hs1
  have a : ∀ q, Admissible n D t s q → c*RangeProof.F n s ≤ q := by
    intro q alg
    obtain ⟨Ω,u,μ,p,r⟩ := toColumn alg ht
    let := u
    let := p
    exact low s hs hs1 μ r
  obtain ⟨R,y⟩ := full D s hs (by linarith)
  exact ⟨⟨opt_lower h hs a,opt_upper h ⟨_,a⟩ (y.forget ht)⟩,R,y⟩

theorem fixed_compare {n : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s<1)
    (hn : 0<(n:ℝ)) (lg : 4/s^2 ≤ log n) :
    (n:ℝ)*log (log n) ≤ RangeProof.F n s ∧
    RangeProof.F n s ≤ (2/s^2)*n*log (log n) := by
  have sp := sq_pos_of_pos hs
  have su : s^2 ≤ 1 := by nlinarith
  have lp : 0 < log n := lt_of_lt_of_le (by positivity) lg
  rw [div_le_iff₀ sp] at lg
  have cmp := mul_le_of_le_one_right lp.le su
  have lg1 : 1 ≤ log n := by linarith
  have ll := log_nonneg lg1
  have sq : (log n)^2 ≤ 4*n := by
    have e := pow_le_pow_left₀ (show 0 ≤ log n/2 by linarith)
      (show log n/2 ≤ exp (log n/2) by linarith [add_one_le_exp (log n/2)]) 2
    rw [sq (exp _),← exp_add,add_halves,exp_log hn] at e
    linarith
  have l1 : log n ≤ n*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left lg lp.le,mul_le_mul_of_nonneg_right sq sp.le]
  have l2 : log n ≤ log n/s^2 := (le_div_iff₀ sp).mpr cmp
  have l : log n ≤ RangeProof.D n s := le_min l1 l2
  have u : 1+RangeProof.D n s ≤ (log n)^2 := by
    apply le_trans (add_le_add le_rfl (min_le_right ..))
    have e : log n/s^2 ≤ (log n)^2/4 := by
      rw [div_le_iff₀ sp]
      linarith only [mul_le_mul_of_nonneg_left lg lp.le]
    nlinarith
  have lg2 := Real.log_le_log (show 0<1+RangeProof.D n s by linarith) u
  rw [log_pow,Nat.cast_ofNat] at lg2
  constructor
  · exact mul_le_mul ((le_div_iff₀ sp).mpr (mul_le_of_le_one_right hn.le su))
      (log_le_log lp (by linarith)) ll (by positivity)
  exact (mul_le_mul_of_nonneg_left lg2 (show 0≤(n:ℝ)/s^2 by positivity)).trans_eq (by ring)

theorem fixed_rate
    (hyp : ∀ {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s),
      0<s → ∀ D, Exact n D s M (4096*n*P.p*M))
    {s : ℝ} (hs : 0<s) (hs' : s<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ P, Between P → ∀ D t,
      (t = .gap ∨ t = .both) →
      (c*n*log (log n) ≤ optimum P n D t s ∧
       optimum P n D t s ≤ (8000000000000000/s^2)*n*log (log n)) ∧
      ∃ R : ℕ, Exact n D s R ((8000000000000000/s^2)*n*log (log n)) := by
  obtain ⟨c,hc,h⟩ := unified hyp hs hs'
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [h,lim.eventually (eventually_ge_atTop (4/s^2)),eventually_ge_atTop 1]
    with n hn lg hp
  intro nz P good D t ht
  obtain ⟨⟨lo,hi⟩,R,y⟩ := hn P good D t ht s hs le_rfl
  obtain ⟨l,u⟩ := fixed_compare hs (by linarith) (by exact_mod_cast hp) lg
  have low := (mul_le_mul_of_nonneg_left l hc.le).trans lo
  have up : 4000000000000000*RangeProof.F n s ≤
      (8000000000000000/s^2)*n*log (log n) :=
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 4000000000000000)).trans_eq (by ring)
  exact ⟨⟨by rwa [mul_assoc],hi.trans up⟩,R,y.more up⟩
#print axioms unified
#print axioms fixed_rate
end
end Thin