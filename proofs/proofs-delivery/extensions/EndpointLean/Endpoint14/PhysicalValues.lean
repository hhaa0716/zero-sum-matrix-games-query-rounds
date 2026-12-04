import Endpoint14.PrefixCount
import Endpoint14.Calibration

/-! Values of the calibrated physical inputs with all hidden row placements.
The extra `none` row is a public zero row of the logical array. Arbitrarily
many background physical rows can thus be obtained by public replication. -/

namespace Endpoint14.PhysicalTree

open AddressBridge TreeDual TreeWeights WordFamily PrefixCount Phase Calibration

abbrev CoreRow (a k R : ℕ) := Address a (2^a*(k+1)) R
abbrev CoreCol (a k m : ℕ) := ColumnsFor a (Word (k+1) m)

def signedQ (v : ℚ) : Entry := if v = -1 then .neg else if v = 1 then .pos else .zero

theorem signedQ_pay {v : ℚ} (h : v = -1 ∨ v = 0 ∨ v = 1) : (signedQ v).pay = v := by
  rcases h with h|h|h <;> rw [h] <;> norm_num [signedQ,Entry.pay]

abbrev Signed (v : ℚ) : Prop := v = -1 ∨ v = 0 ∨ v = 1

private theorem signed_boardFor {a k : ℕ} (b : Bool) (r : CoreRows a k) (c : CoreCols a k) :
    Signed (boardFor b r c) := by
  have s : Signed (strongBoard r c) := signed_entry (coreColumn c) r
  cases b with
  | true => exact s
  | false =>
    change Signed (weakBoard r c)
    by_cases e : r = timeRow (Fin.last (2^a*(k+1)))
    · subst r
      rw [weak_last_zero]
      exact Or.inr (Or.inl rfl)
    · simpa [weakBoard,atom,e] using s

theorem actual_signed {a k R m : ℕ} (w : World a k R m) (b : Bool)
    (q : Slot a k m R) : Signed (actual w b q) := by
  classical
  rcases q with ⟨r,c⟩
  let f : CoreRows a k ↪ CoreRow a k R := placement (fun t => w (.inl t))
  let A : CoreRows a k → CoreCol a k m → ℚ :=
    fun i j => boardFor b i (compressColumns (secret w) j)
  change Signed (placeRows f A r c)
  by_cases h : r ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    rw [placeRows_at]
    exact signed_boardFor b _ _
  · have ne (i : CoreRows a k) : f i ≠ r := fun eq => h ⟨i,eq⟩
    exact Or.inr (Or.inl (by simp [placeRows,ne]))

noncomputable def coreEntry {a k R m : ℕ} (w : World a k R m) (b : Bool) :
    Option (CoreRow a k R) → CoreCol a k m → Entry
  | .none, _ => .zero
  | .some r, c => signedQ (actual w b (r,c))

noncomputable def physical {a k R m : ℕ} (w : World a k R m) (b : Bool) (g : ℕ) :
    ((Option (CoreRow a k R) ⊕ Fin g) × Bool) → ((CoreCol a k m ⊕ Fin g) × Bool) → ℚ :=
  binaryBoard (withUnits (coreEntry w b) g)

private def someRow (I : Type) : I ↪ Option I := ⟨some, fun _ _ h => Option.some.inj h⟩

private theorem coreEntry_value {a k R m : ℕ} (w : World a k R m) (b : Bool) {v : ℚ}
    (nonneg : 0 ≤ v) (value : HiddenPath.HasValue (fun r c => actual w b (r,c)) v) :
    HiddenPath.HasValue (fun r c => (coreEntry w b r c).pay) v := by
  classical
  let f := someRow (CoreRow a k R)
  let A := fun (r : CoreRow a k R) (c : CoreCol a k m) => actual w b (r,c)
  have same : (fun r c => (coreEntry w b r c).pay) = placeRows f A := by
    funext r c
    cases r with
    | none => simp [coreEntry,Entry.pay,placeRows,f,someRow]
    | some r =>
      change (signedQ (actual w b (r,c))).pay = placeRows f A (f r) c
      rw [placeRows_at]
      exact signedQ_pay (actual_signed w b (r,c))
  rw [same]
  exact placeRows_value f A nonneg value

/-- These are values of the concrete binary arrays used by the transcript
reduction, for every world of independent slots and secret letters. -/
theorem physical_values {a k R m : ℕ} (hm : 2 ≤ m) (w : World a k R m) (g : ℕ) :
    HiddenPath.HasValue (physical w false g) (1/2) ∧
    HiddenPath.HasValue (physical w true g)
      (1/2 + 1/(2*((denominator a (2^a*(k+1)) : ℚ)+g))) := by
  have Dpos : 0 < (denominator a (2^a*(k+1)) : ℚ) := by unfold denominator; positivity
  obtain ⟨weak,strong⟩ := placed_dictionary_core_values hm (secret w)
    (placement (fun t => w (.inl t)))
  exact binary_strong_and_weak (coreEntry w false) (coreEntry w true) _ Dpos g
    (coreEntry_value w false le_rfl weak) (coreEntry_value w true (by positivity) strong)

theorem physical_binary {a k R m : ℕ} (w : World a k R m) (b : Bool) (g : ℕ)
    (r : (Option (CoreRow a k R) ⊕ Fin g) × Bool) (c : (CoreCol a k m ⊕ Fin g) × Bool) :
    physical w b g r c = 0 ∨ physical w b g r c = 1 :=
  binary_board_entries _ _ _

/-- Public relabeling and repetition of physical actions transport both
sides of the saddle certificate, for arbitrary surjective index maps. -/
theorem surjective_value {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (A : I → J → ℚ)
    (rr : I' → I) (cc : J' → J) (hr : Function.Surjective rr)
    (hc : Function.Surjective cc) {v : ℚ} (hv : HiddenPath.HasValue A v) :
    HiddenPath.HasValue (fun i j => A (rr i) (cc j)) v := by
  classical
  let ri := Function.surjInv hr
  let ci := Function.surjInv hc
  have rr_sec : ∀ i, rr (ri i) = i := Function.rightInverse_surjInv hr
  have cc_sec : ∀ j, cc (ci j) = j := Function.rightInverse_surjInv hc
  obtain ⟨x,y,hx,hy⟩ := hv
  refine ⟨Weights.push x ri, Weights.push y ci, ?_, ?_⟩
  · intro j
    simpa only [Weights.payoff_push, rr_sec] using hx (cc j)
  · intro i
    simpa only [Weights.payoff_push, cc_sec] using hy (rr i)

end Endpoint14.PhysicalTree
