import GapRationalReadout
import AdaptiveTranscript

/-! A promised value can be recognized without inspecting the hidden input:
the decoder tests a *public interval*, obtained from the paid transcript.
On ambiguity the public rule buys one complete table; its output on this
branch is computed by reconstructing that table from the returned entries.
The final charge formula includes the paths on which certification fails. -/
namespace Paper01.FareyStopping
open Adaptive GapRationalReadout MeasureTheory
open scoped Classical
noncomputable section

def candidate (P : ℝ → Prop) (l u v : ℝ) : Prop := P v ∧ l ≤ v ∧ v ≤ u

def decodeInterval (P : ℝ → Prop) (l u : ℝ) : Option ℝ :=
  if h : ∃! v, candidate P l u v then some h.choose else none

theorem decode_sound {P : ℝ → Prop} {l u v z : ℝ} (hv : candidate P l u v)
    (hz : decodeInterval P l u = some z) : z = v := by
  unfold decodeInterval at hz
  split at hz
  next h =>
    have hz' := Option.some.inj hz
    exact hz'.symm.trans (h.choose_spec.2 v hv).symm
  next h => contradiction

/-- The width need only be smaller than the separation *at the true value*. -/
theorem decode_of_width {P : ℝ → Prop} {l u v g : ℝ}
    (hv : candidate P l u v) (hsep : ∀ t, P t → t ≠ v → g ≤ |t-v|)
    (hn : u-l < g) : decodeInterval P l u = some v := by
  have unique : ∃! t, candidate P l u t := by
    refine ⟨v,hv,?_⟩
    intro t ht
    by_contra ne
    have gap := hsep t ht.1 ne
    have lew : |t-v| ≤ u-l := abs_le.mpr ⟨by linarith [ht.2.1,hv.2.2],
      by linarith [ht.2.2,hv.2.1]⟩
    linarith
  have hc : decodeInterval P l u = some unique.choose := dif_pos unique
  exact hc.trans (congrArg some (decode_sound hv hc))

theorem decode_fraction {D : ℕ} (hD : 0 < D) {l u v : ℝ} (hv : BoundedFraction D v)
    (hl : l ≤ v) (hu : v ≤ u) (hw : u-l < 1/(D:ℝ)^2) :
    decodeInterval (BoundedFraction D) l u = some v :=
  decode_of_width ⟨hv,hl,hu⟩ (fun _ ht ne => separation hD ht hv ne) hw

variable {Cell Entry : Type} [Fintype Cell] [Inhabited Entry]

/-- A single optional extra batch after the specified prefix. -/
def completeRule (base : Rule Cell Entry) (T : ℕ)
    (cert : Transcript Cell Entry → Option ℝ) : Rule Cell Entry :=
  fun t h => if t < T then base t h
    else if t = T ∧ cert h = none then Finset.univ.toList else []

omit [Inhabited Entry] in
theorem prefix_run (base : Rule Cell Entry) (T : ℕ) (cert : Transcript Cell Entry → Option ℝ)
    (A : Cell → Entry) {t : ℕ} (ht : t ≤ T) :
    run (completeRule base T cert) (fun _ => A) t = run base (fun _ => A) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, ih (by omega), completeRule, if_pos (show t<T by omega)]

def readTable (b : List (Cell × Entry)) (c : Cell) : Entry :=
  if h : ∃ e, (c,e) ∈ b then h.choose else default

theorem readTable_all (A : Cell → Entry) :
    readTable (Finset.univ.toList.map (fun x => (x,A x))) = A := by
  funext c
  have h : ∃ e, (c,e) ∈ Finset.univ.toList.map (fun x => (x,A x)) :=
    ⟨A c,List.mem_map.mpr ⟨c,by simp,rfl⟩⟩
  rw [readTable,dif_pos h]
  obtain ⟨x,_,hx⟩ := List.mem_map.mp h.choose_spec
  have e₁ : x = c := congrArg Prod.fst hx
  have e₂ : A x = h.choose := congrArg Prod.snd hx
  simpa only [e₁] using e₂.symm

def finish (cert : Transcript Cell Entry → Option ℝ) (value : (Cell → Entry) → ℝ) :
    Transcript Cell Entry → ℝ
  | [] => 0
  | batch :: prior => (cert prior).getD (value (readTable batch))

/-- The strategy never inserts the hidden value as a fallback. On a failed
certificate its returned record itself determines every entry. -/
theorem complete_exact (base : Rule Cell Entry) (T : ℕ)
    (cert : Transcript Cell Entry → Option ℝ) (value : (Cell → Entry) → ℝ)
    (A : Cell → Entry)
    (hs : ∀ z, cert (run base (fun _ => A) T) = some z → z = value A) :
    finish cert value (run (completeRule base T cert) (fun _ => A) (T+1)) = value A := by
  simp only [run, prefix_run base T cert A le_rfl, finish, completeRule, lt_self_iff_false,
    if_false, true_and, eq_self]
  cases h : cert (run base (fun _ => A) T) with
  | none => simp [readTable_all]
  | some v => exact hs v h

omit [Inhabited Entry] in
theorem complete_cost (base : Rule Cell Entry) (T : ℕ)
    (cert : Transcript Cell Entry → Option ℝ) (A : Cell → Entry) :
    queryCount (run (completeRule base T cert) (fun _ => A) (T+1)) =
      queryCount (run base (fun _ => A) T) +
        (if cert (run base (fun _ => A) T) = none then Fintype.card Cell else 0) := by
  rw [queryCount_succ, prefix_run base T cert A le_rfl]
  by_cases h : cert (run base (fun _ => A) T) = none <;> simp [completeRule,h,add_comm]

omit [Inhabited Entry] in
/-- Expected supplemental cost for arbitrary probability tapes, with the
exception expressed on the actual transcript. -/
theorem expected_extra {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : Ω → Rule Cell Entry) (T : ℕ) (cert : Ω → Transcript Cell Entry → Option ℝ)
    (A : Cell → Entry) (bad : Set Ω)
    (hb : bad = {ω | cert ω (run (base ω) (fun _ => A) T) = none})
    (hm : MeasurableSet bad) {p : ℝ} (hp : μ.real bad ≤ p) :
    (∫ ω, ((queryCount (run (completeRule (base ω) T (cert ω)) (fun _ => A) (T+1)) : ℝ) -
      (queryCount (run (base ω) (fun _ => A) T) : ℝ)) ∂μ) ≤ p * Fintype.card Cell := by
  let inc (ω : Ω) : ℝ :=
    (queryCount (run (completeRule (base ω) T (cert ω)) (fun _ => A) (T+1)) : ℝ) -
      (queryCount (run (base ω) (fun _ => A) T) : ℝ)
  have hi : inc = bad.indicator (fun _ => (Fintype.card Cell : ℝ)) := by
    funext ω
    dsimp only [inc]
    rw [complete_cost, Nat.cast_add, add_sub_cancel_left]
    by_cases hw : ω ∈ bad
    · have hc : cert ω (run (base ω) (fun _ => A) T) = none := by
        simpa only [hb,Set.mem_ofPred_eq] using hw
      simp [hc,hw]
    · have hc : cert ω (run (base ω) (fun _ => A) T) ≠ none :=
        fun h => hw (by simpa only [hb,Set.mem_ofPred_eq] using h)
      simp [hc,hw]
  change ∫ ω, inc ω ∂μ ≤ _
  rw [hi, integral_indicator_const _ hm, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)

abbrev Square (n : ℕ) := Fin n × Fin n

def gridCert {n : ℕ} (D : ℕ) (bounds : Transcript (Square n) ℚ → ℝ × ℝ)
    (h : Transcript (Square n) ℚ) : Option ℝ :=
  decodeInterval (BoundedFraction D) (bounds h).1 (bounds h).2

/-- On every private tape and every promised board, a sound interval
certificate or an actual extra sweep returns the exact value. -/
theorem exact_on_tape {n D : ℕ} (base : Rule (Square n) ℚ) (T : ℕ)
    (bounds : Transcript (Square n) ℚ → ℝ × ℝ) (value : (Square n → ℚ) → ℝ)
    (A : Square n → ℚ) (promised : BoundedFraction D (value A))
    (sound : let b := bounds (run base (fun _ => A) T)
             b.1 ≤ value A ∧ value A ≤ b.2) :
    finish (gridCert D bounds) value
      (run (completeRule base T (gridCert D bounds)) (fun _ => A) (T+1)) = value A :=
  complete_exact base T _ value A (fun _ h => decode_sound ⟨promised,sound⟩ h)

/-- A true-value spacing and an upper bound on the probability of a wide
*observed* interval pay for one optional full sweep. No independence between
the width and the prior fees is required. -/
theorem two_extra {n D : ℕ} (hn : 0 < n)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : Ω → Rule (Square n) ℚ) (T : ℕ)
    (bounds : Ω → Transcript (Square n) ℚ → ℝ × ℝ) (A : Square n → ℚ) {v g : ℝ}
    (promised : BoundedFraction D v)
    (sep : ∀ t, BoundedFraction D t → t ≠ v → g ≤ |t-v|)
    (sound : ∀ ω, let b := bounds ω (run (base ω) (fun _ => A) T)
                  b.1 ≤ v ∧ v ≤ b.2)
    (hm : MeasurableSet {ω | gridCert D (bounds ω) (run (base ω) (fun _ => A) T) = none})
    (tail : μ.real {ω | let b := bounds ω (run (base ω) (fun _ => A) T)
                        g ≤ b.2-b.1} ≤ 2/(n:ℝ)^2) :
    (∫ ω, ((queryCount (run (completeRule (base ω) T (gridCert D (bounds ω)))
          (fun _ => A) (T+1)) : ℝ) -
      (queryCount (run (base ω) (fun _ => A) T) : ℝ)) ∂μ) ≤ 2 := by
  let bad : Set Ω := {ω | gridCert D (bounds ω) (run (base ω) (fun _ => A) T) = none}
  have sub : bad ⊆ {ω | let b := bounds ω (run (base ω) (fun _ => A) T); g ≤ b.2-b.1} := by
    intro ω hw
    let b := bounds ω (run (base ω) (fun _ => A) T)
    change gridCert D (bounds ω) (run (base ω) (fun _ => A) T) = none at hw
    change g ≤ b.2-b.1
    by_contra! h
    have correct : gridCert D (bounds ω) (run (base ω) (fun _ => A) T) = some v :=
      decode_of_width ⟨promised,sound ω⟩ sep h
    rw [hw] at correct
    contradiction
  have bound := expected_extra μ base T (fun ω => gridCert D (bounds ω)) A bad rfl hm
    ((measureReal_mono sub (measure_ne_top _ _)).trans tail)
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  simpa [Square,pow_two, mul_assoc, pos.ne'] using bound

#print axioms decode_fraction
#print axioms complete_exact
#print axioms complete_cost
#print axioms expected_extra
#print axioms exact_on_tape
#print axioms two_extra
end
end Paper01.FareyStopping
