import J5Concentration
import J5ExactParams
import J5Diffuse
import T4Pair

namespace Edge2.Exact
open Finset Real Filter
noncomputable section
variable {m n k : ℕ} {s p K : ℝ}

open Paper01.Upper.IntervalSolver
open scoped Classical

def event (r : Fin n → Fin m × Bool) (s : ℝ) (B : Board m n) : Prop :=
  let v := gameValue (RealBoard (paired r B))
  1/2 ≤ v ∧ v ≤ 1/2+s ∧ (small n s → v = 1/2) ∧
    ∀ y : Mix (Fin n), Secure s (paired r B) y → ∀ i, Fit s y.val (B i)

theorem half [NeZero n] (hm : 0 < m) (r : Fin n → Fin m × Bool) (surj : Function.Surjective r)
    (B : Board m n) : 1/2 ≤ gameValue (RealBoard (paired r B)) := by
  let g := Bandit.Game.make (RealBoard (paired r B)) (by
    intro i j
    rcases pairBinary r B i j with h|h <;>simp [RealBoard,h])
  let y : Mix (Fin n) := ⟨g.q,g.hq⟩
  have e (i : Fin n) : Paper01.Upper.IntervalSolver.mean y (RealBoard (paired r B) i) ≤
      gameValue (RealBoard (paired r B)) := (g.hi i).trans_eq g.exact
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨a,ha⟩ := surj (i,true)
  obtain ⟨b,hb⟩ := surj (i,false)
  have u := e a
  have v := e b
  rw [rowPay,ha] at u
  rw [rowPay,hb] at v
  simp only [if_true,Bool.false_eq_true,if_false] at u v
  linarith

theorem result [NeZero n] (hm : 0 < m) (r : Fin n → Fin m × Bool)
    (surj : Function.Surjective r) (B : Board m n) (hs : 0 < s)
    (good : ¬ failed (if small n s then 0 else s) B) :
    event r s B := by
  rw [failureEq,not_not] at good
  have a : Balanced s B := by
    obtain ⟨y,hy⟩ := good
    refine ⟨y,fun i => (hy i).trans ?_⟩
    split <;> linarith
  have l := half hm r surj B
  refine ⟨l,balancedValue r a,?_,fun _ win => decodeFit r surj a win⟩
  intro h
  rw [if_pos h] at good
  exact le_antisymm (by linarith [balancedValue r good]) l

def distribution (n : ℕ) (s : ℝ) := priorLaw (count n) n s (density n s)

theorem static (g : Good n) (hs : 0 < s) (hu : s ≤ 1/200) (large : 1 ≤ (n:ℝ)*s^2) :
    E (distribution n s) (fun B => flag (failed (if small n s then 0 else s) B)) ≤
    64/(n:ℝ)+65536/log n := by
  obtain ⟨hk,lk,p0,p1,eq⟩ := g.parameters hs hu large
  have hp : Strict (density n s) := ⟨p0,by linarith⟩
  have l : 0 < log n := by linarith [g.hl]
  have b : 1/expected n s ≤ 65536/log n := (div_le_div_iff₀ hk l).mpr (by linarith)
  refine le_trans ?_ (add_le_add le_rfl b)
  unfold distribution
  split
  next h =>
    apply fine g.pos g.countBounds.2.1 hs (by linarith) hp eq hk
    rw [expected,if_pos h]
    field_simp
    norm_num
  next h =>
    apply coarse (by linarith [g.big]) g.countBounds.2.1 hs (by linarith) hp eq hk _ ((g.divide hs).2 h)
    rw [expected,if_neg h]
    field_simp
    exact le_rfl

theorem paired_value (g : Good n) (hs : 0 < s) (hu : s ≤ 1/200) (large : 1 ≤ (n:ℝ)*s^2)
    (r : Fin n → Fin (count n) × Bool) (surj : Function.Surjective r) :
    E (distribution n s) (fun B => flag (¬event r s B)) ≤ 64/(n:ℝ)+65536/log n := by
  have pn := g.pos
  let : NeZero n := ⟨(show 0 < n by exact_mod_cast pn).ne'⟩
  obtain ⟨_,_,p0,p1,_⟩ := g.parameters hs hu large
  have hp : Strict (density n s) := ⟨p0,by linarith⟩
  have d : Dist (distribution n s) := densityDist hs (by linarith) (fun _ => hp)
  refine le_trans (d.mono ?_) (static g hs hu large)
  intro B
  by_cases h : failed (if small n s then 0 else s) B
  · rw [flag_yes h];exact flag_le _
  rw [flag_no h,flag_no (not_not.mpr (result g.countBounds.1 r surj B hs h))]

theorem precision (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Good n ∧ 64/(n:ℝ)+65536/log n ≤ ε := by
  have a : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual,a.eventually (eventually_ge_atTop (100000/ε))] with n g h
  have l : 0 < log n := by linarith [g.hl]
  refine ⟨g,?_⟩
  have u : 64/(n:ℝ) ≤ 64/log n := div_le_div_of_nonneg_left (by norm_num) l
    (by linarith [log_le_sub_one_of_pos g.pos])
  refine (add_le_add u le_rfl).trans ?_
  rw [←add_div,div_le_iff₀ l]
  linarith [(div_le_iff₀ p).mp h]

theorem lemma3 (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s≤1/200 → 1 ≤ (n:ℝ)*s^2 →
      ∀ r : Fin n → Fin (count n) × Bool, Function.Surjective r →
        E (distribution n s) (fun B => flag (¬event r s B)) ≤ ε := by
  filter_upwards [precision ε p] with n h
  intro s hs hu large r surj
  exact (paired_value h.1 hs hu large r surj).trans h.2

theorem lemma4 :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0<s → s≤1/200 → T ≤ (n:ℝ)*s^2 →
        E (distribution n s) (fun B => flag (¬Edge2.diffuse s (depth n s) B)) ≤ ε := by
  obtain ⟨T,hT,scale⟩ := RangeProof.large_cutoff
  refine ⟨T,hT,fun ε p => ?_⟩
  filter_upwards [precision ε p] with n h
  intro s hs hu large
  let g := h.1
  obtain ⟨_,_,p0,p1,_⟩ := g.parameters hs hu (hT.trans large)
  have hp : Strict (density n s) := ⟨p0,by linarith⟩
  have a := scale _ large
  have l := g.hl
  have pn := g.pos
  refine (diffuse g.countBounds.1 pn l g.lim hs hu hp g.countBounds.2.2 a.2.1 a.1).trans ?_
  have lp : 0 < log n := by linarith
  exact le_trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 64) pn.le).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 65536/log n))) h.2

#print axioms lemma3
#print axioms lemma4
end
end Edge2.Exact