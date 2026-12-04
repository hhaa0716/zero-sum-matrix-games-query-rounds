import HiddenPathValues
import Mathlib.Logic.Function.Basic

/-!
# Repeating or relabeling rows and columns

A map from labels onto their row or column types specifies a payoff matrix by
pullback. A player can implement any distribution on types by putting its mass
on one representative for each type. The opponent may still play any label.
-/

namespace HiddenPathRelabel

open scoped BigOperators

variable {I J R C : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype C]

/-- Place the mass on one representative for each type. -/
noncomputable def liftMass {f : I → R} (hf : Function.Surjective f)
    (w : R → ℚ) (i : I) : ℚ := by
  classical
  exact ∑ r, if Function.surjInv hf r = i then w r else 0

omit [Fintype I] in
theorem liftMass_nonneg {f : I → R} (hf : Function.Surjective f)
    {w : R → ℚ} (hw : ∀ r, 0 ≤ w r) (i : I) : 0 ≤ liftMass hf w i := by
  classical
  exact Finset.sum_nonneg fun r _ => by
    split_ifs <;> simp [hw]

/-- Expected payoff of the lifted strategy against any payoff depending on type. -/
theorem liftMass_expect {f : I → R} (hf : Function.Surjective f)
    (w a : R → ℚ) :
    ∑ i, liftMass hf w i * a (f i) = ∑ r, w r * a r := by
  classical
  simp only [liftMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp [ite_mul, Function.surjInv_eq]

theorem liftMass_total {f : I → R} (hf : Function.Surjective f)
    (w : R → ℚ) : ∑ i, liftMass hf w i = ∑ r, w r := by
  simpa using liftMass_expect hf w (fun _ => 1)

/-- Pure-response tests before and after expanding one type into many labels. -/
theorem lift_pure_tests (A : R → C → ℚ) {f : I → R} {g : J → C}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {x : R → ℚ} {y : C → ℚ} {v : ℚ}
    (hrow : ∀ c, v ≤ ∑ r, x r * A r c)
    (hcol : ∀ r, ∑ c, y c * A r c ≤ v) :
    (∀ j, v ≤ ∑ i, liftMass hf x i * A (f i) (g j)) ∧
    (∀ i, ∑ j, liftMass hg y j * A (f i) (g j) ≤ v) := by
  constructor
  · intro j
    rw [liftMass_expect hf x (fun r => A r (g j))]
    exact hrow (g j)
  · intro i
    rw [liftMass_expect hg y (A (f i))]
    exact hcol (f i)

/-- Interpret chosen representatives as their own types; all other labels share
the ordinary type. In particular a type with only one representative cannot be
silently deleted. -/
noncomputable def decode {S L : Type} (ordinary : S) (rep : S ↪ L) (l : L) : S := by
  classical
  exact if h : ∃ s, rep s = l then Classical.choose h else ordinary

@[simp] theorem decode_rep {S L : Type} (ordinary : S) (rep : S ↪ L) (s : S) :
    decode ordinary rep (rep s) = s := by
  classical
  unfold decode
  split
  · rename_i h
    exact rep.injective (Classical.choose_spec h)
  · rename_i h
    exact (h ⟨s, rfl⟩).elim

theorem decode_unrepresented {S L : Type} (ordinary : S) (rep : S ↪ L) {l : L}
    (hl : ¬ ∃ s, rep s = l) : decode ordinary rep l = ordinary := by
  classical
  simp [decode, hl]

theorem decode_eq_iff_of_ne {S L : Type} {ordinary s : S} (rep : S ↪ L)
    (hs : s ≠ ordinary) (l : L) :
    decode ordinary rep l = s ↔ rep s = l := by
  constructor
  · intro he
    classical
    unfold decode at he
    split at he
    · rename_i h
      rw [← he]
      exact Classical.choose_spec h
    · exact (hs he.symm).elim
  · rintro rfl
    exact decode_rep ordinary rep s

theorem decode_surjective {S L : Type} (ordinary : S) (rep : S ↪ L) :
    Function.Surjective (decode ordinary rep) := fun s => ⟨rep s, decode_rep ordinary rep s⟩

/-- Transport both security strategies and all pure-response certificates
through surjective maps. -/
theorem hasValue_pullback {I J R C : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype C]
    {A : R → C → ℚ} {v : ℚ} (hv : HiddenPath.HasValue A v)
    {f : I → R} {g : J → C} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    HiddenPath.HasValue (fun i j => A (f i) (g j)) v := by
  obtain ⟨x, y, hx, hy⟩ := hv
  let x' : HiddenPath.Strategy I :=
    ⟨liftMass hf x.weight, liftMass_nonneg hf x.nonneg, (liftMass_total hf _).trans x.total⟩
  let y' : HiddenPath.Strategy J :=
    ⟨liftMass hg y.weight, liftMass_nonneg hg y.nonneg, (liftMass_total hg _).trans y.total⟩
  exact ⟨x', y', lift_pure_tests A hf hg hx hy⟩

/-- Label an n × n hidden-path matrix by choosing the marked labels and one
ordinary representative on each side. Every unchosen label is ordinary. -/
noncomputable def labeledMatrix {m n : ℕ} (bit : Bool)
    (rowRep : HiddenPath.Row m ↪ Fin n) (colRep : HiddenPath.Col m ↪ Fin n) :
    Fin n → Fin n → ℚ :=
  fun i j => HiddenPath.matrix bit m
    (decode HiddenPath.ordinary rowRep i) (decode (Sum.inr ()) colRep j)

theorem labeled_exact_gap {m n : ℕ}
    (rowRep : HiddenPath.Row m ↪ Fin n) (colRep : HiddenPath.Col m ↪ Fin n) :
    HiddenPath.HasValue (labeledMatrix false rowRep colRep) (1 / 2) ∧
    HiddenPath.HasValue (labeledMatrix true rowRep colRep) ((1 + HiddenPath.step m) / 2) ∧
    (1 + HiddenPath.step m) / 2 - 1 / 2 =
      1 / (2 * HiddenPath.lengthQ m * (HiddenPath.lengthQ m + 1)) := by
  obtain ⟨hoff, hon, hgap⟩ := HiddenPath.exact_gap m
  have hr := decode_surjective HiddenPath.ordinary rowRep
  have hc := decode_surjective (Sum.inr ()) colRep
  exact ⟨hasValue_pullback hoff hr hc, hasValue_pullback hon hr hc, hgap⟩

end HiddenPathRelabel
