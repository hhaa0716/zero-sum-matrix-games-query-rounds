import GridDecoderBase
import GridRigidity

namespace BinaryReduction.GridDecoder
open Finset Paper01.GridRigidity
noncomputable section

theorem candidate_diameter {k : ℕ} (hk : 0<k) {w : Fin (k+1) → ℝ} {δ η : ℝ}
    (hδ : 0≤δ) (hs : radius k δ < 1/(k:ℝ)) (hη : radius k δ < η)
    {l u : ℝ} (hl : l∈candidates w δ η) (hu : u∈candidates w δ η) :
    u-l ≤ 1/(k:ℝ) := by
  by_contra! gap
  obtain ⟨⟨hlI, _, bl, _, hbl, _, sbl, _, el⟩, pl⟩ := hl
  obtain ⟨⟨huI, au, _, hau, _, sau, _, eu, _⟩, pu⟩ := hu
  obtain ⟨q,hq,hqk,eup,elo⟩ := rigidity hk hlI.1 huI.2 hδ gap hs w au bl hau hbl sau sbl
    (fun i => by linarith [eu i]) (fun i => by linarith [el i])
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have ub : u ≤ (q:ℝ)/k := by
    rcases lt_or_eq_of_le hqk with lt|rfl
    · rcases pu q (by omega) lt with eq|far
      · exact eq.le
      · linarith
    · simpa [hkR.ne'] using huI.2
  have lb : ((q:ℝ)-1)/k ≤ l := by
    by_cases one : q=1
    · simpa [one] using hlI.1
    · let j := q-1
      have jcast : (j:ℝ) = (q:ℝ)-1 := by dsimp [j]; rw [Nat.cast_sub hq]; simp
      rcases pl j (by dsimp [j]; omega) (by dsimp [j]; omega) with eq|far
      · rw [jcast] at eq
        exact eq.ge
      · rw [jcast] at far
        linarith
  have step : (q:ℝ)/k - ((q:ℝ)-1)/k = 1/(k:ℝ) := by ring
  linarith

theorem decode_sound {k : ℕ} (hk : 0<k) {w : Fin (k+1) → ℝ} {δ η v : ℝ}
    (hδ : 0≤δ) (hs : radius k δ < 1/(k:ℝ)) (hη : radius k δ < η)
    (hv : Feasible w δ v) (hp : Promised k η v) :
    |decode w δ η-v| ≤ (1/(k:ℝ))/2 :=
  midpoint_safe (C:=candidates w δ η) ⟨hv,hp⟩ (fun _ h => h.1.1)
    (fun _ hl _ hu => candidate_diameter hk hδ hs hη hl hu)

#print axioms candidate_diameter
#print axioms decode_sound
end
end BinaryReduction.GridDecoder
