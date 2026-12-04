import NearModel

/-! Deterministic part of the sparse terminal perturbation. A group of rows
that covers the terminal column and gives even a small positive average
payoff throughout the rest of the board lifts its value strictly past the
reciprocal threshold. All conclusions here use the paper's maximin value
and full saddle gap. -/

namespace Paper01.GuardNoisePayoffs

open Finset Paper01.Upper IntervalSolver

noncomputable section

variable {n r : ℕ} [NeZero n]

def level (r : ℕ) (p : ℝ) : ℝ := 1 / ((r:ℝ)+1-r*p/2)

private theorem denom_pos (r : ℕ) {p : ℝ} (hp : p ≤ 1) : 0 < (r:ℝ)+1-r*p/2 := by
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hp)
  nlinarith

/-- The guaranteed strictly positive improvement is at least
r p / (2 (r+1)^2), even if p depends on n. -/
theorem margin (hr : 0 < r) {p : ℝ} (hp : 0 < p) (hP : p ≤ 1) :
    0 < (r:ℝ)*p/(2*((r:ℝ)+1)^2) ∧
    1/((r:ℝ)+1) + (r:ℝ)*p/(2*((r:ℝ)+1)^2) ≤ level r p := by
  have hD := denom_pos r hP
  have hR : 0 < (r:ℝ)+1 := by positivity
  have hnon : 0 ≤ ((r:ℝ)*p)^2 := sq_nonneg _
  constructor
  · positivity
  · unfold level
    apply (le_div_iff₀ hD).2
    field_simp
    nlinarith

private def multiplicity (mark : Fin r → Fin n) (i : Fin n) : ℝ :=
  ∑ a : Fin r, if mark a = i then (1:ℝ) else 0

omit [NeZero n] in
private theorem sum_multiplicity (mark : Fin r → Fin n) (g : Fin n → ℝ) :
    ∑ i, multiplicity mark i * g i = ∑ a, g (mark a) := by
  simp only [multiplicity,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private def witness (p : ℝ) (hp : p ≤ 1) (mark : Fin r → Fin n) (f : Mix (Fin n)) : Mix (Fin n) :=
  let a := level r p
  ⟨fun i => a * (1-p/2) * multiplicity mark i + a * f.val i, by
    have ha : 0 ≤ a := (one_div_pos.mpr (denom_pos r hp)).le
    constructor
    · intro i
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg ha (by linarith)) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      · exact mul_nonneg ha (f.property.1 i)
    · have cnt := sum_multiplicity mark (fun _ => 1)
      simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cnt
      simp only [sum_add_distrib,← mul_sum,cnt,f.property.2,mul_one]
      calc
        _ = a * ((r:ℝ)+1-r*p/2) := by ring
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt (denom_pos r hp))⟩

omit [NeZero n] in
private theorem witness_payoff (p : ℝ) (hp : p ≤ 1) (mark : Fin r → Fin n) (f : Mix (Fin n))
    (g : Fin n → ℝ) :
    mean (witness p hp mark f) g =
      (level r p)*(1-p/2)*(∑ a, g (mark a)) + level r p * mean f g := by
  simp only [mean,witness,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [sum_multiplicity]

omit [NeZero n] in
theorem secure {A : Fin n → Fin n → ℝ} (nonneg : ∀ i j, 0 ≤ A i j)
    (term : Fin n) (mark : Fin r → Fin n)
    (cover : ∀ j, j ≠ term → ∃ a, A (mark a) j = 1)
    (f : Mix (Fin n)) {p : ℝ} (hP : p ≤ 1)
    (spread : ∀ j, j ≠ term → p/2 ≤ mean f (fun i => A i j))
    (terminal : mean f (fun i => A i term) = 1) :
    ∃ x : Mix (Fin n), lower A x (level r p) := by
  refine ⟨witness p hP mark f,?_⟩
  have ha : 0 ≤ level r p := (one_div_pos.mpr (denom_pos r hP)).le
  have hc : 0 ≤ level r p*(1-p/2) := mul_nonneg ha (by linarith)
  intro j
  rw [witness_payoff]
  by_cases hj : j = term
  · subst j
    rw [terminal,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hc (sum_nonneg fun a _ => nonneg _ _))
  · obtain ⟨a,ha1⟩ := cover j hj
    have hS := Finset.single_le_sum (f := fun b => A (mark b) j)
      (fun b _ => nonneg _ _) (Finset.mem_univ a)
    rw [ha1] at hS
    have h1 := mul_le_mul_of_nonneg_left hS hc
    have h2 := mul_le_mul_of_nonneg_left (spread j hj) ha
    linarith

omit [NeZero n] in
theorem value_bound {A : Fin n → Fin n → ℝ} (unit : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (term : Fin n) (mark : Fin r → Fin n)
    (cover : ∀ j, j ≠ term → ∃ a, A (mark a) j = 1)
    (f : Mix (Fin n)) {p : ℝ} (hP : p ≤ 1)
    (spread : ∀ j, j ≠ term → p/2 ≤ mean f (fun i => A i j))
    (terminal : mean f (fun i => A i term) = 1) :
    level r p ≤ gameValue A := by
  obtain ⟨x,hx⟩ := secure (fun i j => (unit i j).1) term mark cover f hP spread terminal
  exact (bounds_value hx (sound_initial unit x f).2).1

/-- A small full gap forces mass on the row set F when precisely F covers
the terminal column. This inequality uses the actual strong value, which
can exceed the explicit lower bound above. -/
theorem gap_forces_mass (A : Fin n → Fin n → ℝ) (term : Fin n) (F : Finset (Fin n))
    (terminal : ∀ i, A i term = if i ∈ F then 1 else 0)
    (x y : Mix (Fin n)) {s : ℝ} (hg : fullGap A x y ≤ s) :
    gameValue A - s ≤ ∑ i ∈ F, x.val i := by
  let H := univ.sup' univ_nonempty (fun i => mean y (A i))
  let L := univ.inf' univ_nonempty (fun j => mean x (fun i => A i j))
  have hU : upper A y H := fun i => le_sup' (fun z => mean y (A z)) (mem_univ i)
  have hL : lower A x L := fun j => inf'_le (fun z => mean x (fun i => A i z)) (mem_univ j)
  have hv := (bounds_value hL hU).2
  have ht := hL term
  have he : mean x (fun i => A i term) = ∑ i ∈ F, x.val i := by
    simp [mean,terminal,mul_ite]
  rw [he] at ht
  change H - L ≤ s at hg
  linarith

/-- Midpoint accuracy at s/2 cannot hold on both a weak zero-value board
and the strong board if its explicit lower certificate exceeds s. -/
theorem separated {A W : Fin n → Fin n → ℚ} {r : ℕ} {p s z : ℝ}
    (zero : gameValue (fun i j => (W i j:ℝ)) = 0)
    (strong : level r p ≤ gameValue (fun i j => (A i j:ℝ))) (strict : s < level r p) :
    NearModel.Good W (s/2) .value z → ¬NearModel.Good A (s/2) .value z := by
  intro hw ha
  change |z-gameValue (fun i j => (W i j:ℝ))| ≤ s/2 at hw
  change |z-gameValue (fun i j => (A i j:ℝ))| ≤ s/2 at ha
  rw [zero,sub_zero] at hw
  linarith [(abs_le.mp hw).2,(abs_le.mp ha).1]

private def uniformRows (F : Finset (Fin n)) (hF : F.Nonempty) : Mix (Fin n) :=
  ⟨fun i => if i ∈ F then 1/(F.card:ℝ) else 0, by
    have hc : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
    constructor
    · intro i
      dsimp only
      split_ifs <;> positivity
    · simp [hc.ne']⟩

omit [NeZero n] in
private theorem uniform_payoff (F : Finset (Fin n)) (hF : F.Nonempty) (g : Fin n → ℝ) :
    mean (uniformRows F hF) g = (∑ i ∈ F, g i) / F.card := by
  simp [mean,uniformRows,ite_mul,←Finset.mul_sum,div_eq_inv_mul]

/-- Concrete binary input assumptions suffice for the value and full-gap
claims. The only stochastic premise needed downstream is a lower bound on
the number of F-hits in each nonterminal column. -/
theorem counted_binary (A : Fin n → Fin n → ℚ) (binary : NearModel.Binary A)
    (term : Fin n) (F : Finset (Fin n)) (hF : F.Nonempty) (mark : Fin r → Fin n)
    (cover : ∀ j, j ≠ term → ∃ a, A (mark a) j = 1)
    (terminal : ∀ i, A i term = if i ∈ F then 1 else 0) {p : ℝ} (hp : p ≤ 1)
    (counts : ∀ j, j ≠ term → (p/2) * F.card ≤ ((F.filter (fun i => A i j = 1)).card:ℝ)) :
    level r p ≤ gameValue (fun i j => (A i j:ℝ)) ∧
      ∀ (s : ℝ) (x y : HiddenPath.Search.Mixed (Fin n)), NearModel.Good A s .gap (x,y) →
        level r p - s ≤ ∑ i ∈ F, x.weight i := by
  have hrpos : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have units (i j : Fin n) : (A i j:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    rcases binary i j with h|h <;> simp [h]
  have hf (j : Fin n) (hj : j ≠ term) :
      p/2 ≤ mean (uniformRows F hF) (fun i => (A i j:ℝ)) := by
    rw [uniform_payoff]
    apply (le_div_iff₀ hrpos).mpr
    have one (i : Fin n) : (A i j:ℝ) = if A i j = 1 then (1:ℝ) else 0 := by
      rcases binary i j with h|h <;> simp [h]
    simp only [one, Finset.sum_boole]
    exact counts j hj
  have termReal (i : Fin n) : (A i term:ℝ) = if i ∈ F then 1 else 0 := by
    by_cases hi : i ∈ F <;> simp [terminal,hi]
  have ht : mean (uniformRows F hF) (fun i => (A i term:ℝ)) = 1 := by
    rw [uniform_payoff]
    simp [termReal,hrpos.ne']
  have v := value_bound units term mark (fun j hj => by
    obtain ⟨a,ha⟩ := cover j hj
    exact ⟨a,by simp [ha]⟩) (uniformRows F hF) hp hf ht
  refine ⟨v,?_⟩
  intro s x y hg
  exact (sub_le_sub_right v s).trans (gap_forces_mass _ term F termReal
    (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) hg)

#print axioms margin
#print axioms value_bound
#print axioms gap_forces_mass
#print axioms separated
#print axioms counted_binary

end
end Paper01.GuardNoisePayoffs
