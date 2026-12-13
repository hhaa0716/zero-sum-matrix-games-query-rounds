import J5Decision
import V2Distribution

namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

abbrev Data (m k : ℕ) (J : Type) := Fin m → Hidden k J
structure Plan (m k n : ℕ) (J : Type) (s : ℝ) where
  build : Data m k J → Board n
  read : Fin m → Cell n → Prop
  localize : ∀ i A, localInput (fun z => build (Function.update A i z)) (read i)
  disjoint : ∀ c, ∑ i, flag (read i c) ≤ 1
  weak : ∀ A : Data m k J, (∀ i, S (A i) ≤ 0) → value (build A) ≤ 1/2
  strong : ∀ A : Data m k J, ∀ i, √(k:ℝ)/512 ≤ S (A i) → 1/2+2*s ≤ value (build A)

variable {m : ℕ} [NeZero m] [NeZero k] {s : ℝ}

def nullLaw (m k : ℕ) [NeZero k] (J : Type) [Fintype J] [Nonempty J] :=
  Law.joint (fun _ : Fin m => minus k J)

def alt (k : ℕ) [NeZero k] (J : Type) [Fintype J] [Nonempty J] {m : ℕ} (i : Fin m) :=
  Law.joint (Function.update (fun _ : Fin m => minus k J) i (plus k J))

def someLaw (m k : ℕ) [NeZero k] [NeZero m] (J : Type) [Fintype J] [Nonempty J] :=
  (rand (Fin m)).mix (alt k J)

namespace Plan
variable (P : Plan m k n J s)

omit [NeZero m] in
theorem low :
    (nullLaw m k J).E (fun A => flag (1/2 < value (P.build A))) ≤ 0 := by
  apply le_trans _ ((nullLaw m k J).const 0).le
  apply Law.mono_on
  intro A h
  apply le_of_eq
  apply flag_no
  apply not_lt.mpr
  apply P.weak
  intro i
  apply mild
  by_contra! no
  have e := le_antisymm no ((minus k J).nn _)
  change 0 < ∏ j, (minus k J).wt (A j) at h
  rw [prod_eq_zero (mem_univ i) e] at h
  exact lt_irrefl _ h

theorem high :
    (someLaw m k J).E (fun A => flag (value (P.build A) < 1/2+2*s)) ≤ 1/32 := by
  rw [someLaw,Law.average]
  apply le_trans _ ((rand (Fin m)).const _).le
  apply Law.mono
  intro i
  rw [alt,Law.resample]
  apply le_trans _ ((nullLaw m k J).const _).le
  apply Law.mono
  intro A
  apply le_trans _ (rare (k:=k) (J:=J))
  apply Law.mono
  intro z
  exact bad_of (fun h => not_lt.mpr (P.strong _ i (by rw [Function.update_self];exact le_of_not_gt h)))

omit [NeZero m] in
theorem compare (i : Fin m) {t : DT n} (ok : Ok ∅ N t) :
    (alt k J i).E (fun A => eval t (P.build A)) -
      (nullLaw m k J).E (fun A => eval t (P.build A)) ≤
    1/16 + (2/limit k J)*(nullLaw m k J).E (fun A => bill (P.read i) t (P.build A)) := by
  let law := fun _ : Fin m => minus k J
  rw [alt,Law.resample,nullLaw,Law.fresh law i (fun A => eval t (P.build A)),
    Law.fresh law i (fun A => bill (P.read i) t (P.build A)),Law.sub]
  have b := (Law.joint law).mono (fun A =>
    distinguish (fun z => P.build (Function.update A i z)) (P.read i) (P.localize i A) ok)
  rw [Law.add,Law.const,Law.smul] at b
  exact b

theorem close {t : DT n} (ok : Ok ∅ N t)
    (hc : (N:ℝ) ≤ m * limit k J / 64) :
    (someLaw m k J).E (fun A => eval t (P.build A)) -
      (nullLaw m k J).E (fun A => eval t (P.build A)) ≤ 1/8 := by
  let U := nullLaw m k J
  let V := rand (Fin m)
  let cost (i : Fin m) (A : Data m k J) := bill (P.read i) t (P.build A)
  have h : V.E (fun i => U.E (cost i)) ≤ limit k J/64 := by
    have e := U.mono (fun A => total P.read P.disjoint ok (P.build A))
    rw [Law.const,Law.sumE U cost] at e
    change (∑ i, (1/(Fintype.card (Fin m):ℝ)) * U.E (cost i)) ≤ _
    rw [←mul_sum,Fintype.card_fin,one_div,inv_mul_eq_div,
      div_le_iff₀ (by have := NeZero.pos m;positivity)]
    linarith
  have a := V.mono (fun i => P.compare i ok)
  rw [←Law.sub,Law.const,Law.add,Law.const,Law.smul] at a
  rw [someLaw,Law.average]
  apply a.trans
  have p : 0 < limit k J := limit_pos
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/limit k J)) _) ?_
  field_simp
  linarith

#print axioms close
#print axioms high
end Plan
end
end J5Hard