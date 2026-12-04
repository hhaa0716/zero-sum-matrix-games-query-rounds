import PairRiskCore
import PairBoardFacts
import PairCouple
import PairHiddenMass
import PairFiniteInput
import PairEnvelope
import NoiseWorld

/-! At the cofinal power dimensions, derive both deterministic native
success counts from the simulator's common collision estimate. The
background, hidden-inner-set, and payoff steps are fully instantiated. -/
namespace Paper01.PairDeterministic

open Finset Adaptive NearSimulation PairScale PairBase NearModel
open BinaryReduction PairEnvelope
open scoped Classical
noncomputable section

theorem certificates (N R B : ℕ) (hN : 2≤N) (hR : R≤200)
    (collisionBound :
      letI : NeZero (n N) := ⟨(PairEnvelope.dim_pos hN).ne'⟩
      letI : NeZero (d N) := ⟨(PairScale.parameters hN).1.ne'⟩
      ∀ ask : Rule (Cell (n N)) ℚ,
      ((PairAdaptive.badWorlds (d:=d N) 99 (t N) (m N) (g N) ask B).card:ℝ) ≤
        collision N B * Fintype.card (PairBase.World (n N) (d N))) :
    PairEnvelope.Certificates N R B hN := by
  classical
  let _ : NeZero (n N) := ⟨(PairEnvelope.dim_pos hN).ne'⟩
  let _ : NeZero (d N) := ⟨(PairScale.parameters hN).1.ne'⟩
  let W := PairBase.World (n N) (d N)
  let A := board (n:=n N) (d:=d N) 99 (t N) (m N) (g N)
  let D := univ.filter (fun w : W => ¬ goodBackground (g N) w)
  let E (ask : Rule (Cell (n N)) ℚ) := PairAdaptive.badWorlds (d:=d N) 99 (t N) (m N) (g N) ask B
  let sim (ask : Rule (Cell (n N)) ℚ) (w : W) :=
    run (capped ask B) (PairAdaptive.sim 99 (t N) (m N) w) R
  let realTrace (ask : Rule (Cell (n N)) ℚ) (bit : Bool) (w : W) :=
    run (capped ask B) (fun _ q => A bit w q.1 q.2) R
  let par := PairFiniteInput.parameters hN
  have hu : t N 99 < n N := (par.nested 0 99 (by decide) le_rfl).trans_lt par.core
  have hg : g N ≤ n N := par.rows.2.1.trans par.rows.2.2
  have Dsmall : (D.card:ℝ) ≤ density N * Fintype.card W :=
    Full201.Noise.bad_density_hoeffding hg par.colors
  have densityGood (w : W) (hw : w ∉ D) : goodBackground (g N) w := by
    by_contra h
    exact hw (mem_filter.mpr ⟨mem_univ _,h⟩)
  have same (ask) (w : W) (hw : w ∉ E ask) (bit : Bool) :
      sim ask w = realTrace ask bit w :=
    PairAdaptive.agrees par.nested par.terminal par.rows.2.1 ask B R hR w hw bit
  have hs : (1/100:ℝ) ≤ 1/((99:ℝ)+1) := by norm_num
  change PairExpected.HardAt .value (1/200) R B (fun z : Bool × W => A z.1 z.2)
    (1/2 + collision N B + density N) ∧
    PairExpected.HardAt .gap (1/100) R B (A true)
      (collision N B + density N + heavy N)
  constructor
  · intro ask dec
    let out (bit : Bool) (w : W) := dec (realTrace ask bit w)
    rw [show (1/200:ℝ) = (1/100)/2 by norm_num]
    apply PairRiskCore.value_disjoint A out _ _ _ (E ask) D (collisionBound ask) Dsmall
    · intro w hw
      exact congrArg dec ((same ask w hw false).symm.trans (same ask w hw true))
    · intro w hw z
      exact PairBoardFacts.separated (t N) w (by decide : 0 < 99) par.distinct.le
        par.terminal hu par.rows.1 par.rows.2.1 hg (densityGood w hw) hs z
  · intro ask dec
    let out (w : W) := dec (realTrace ask true w)
    let simOut (w : W) := dec (sim ask w)
    let c := (99:ℝ)*(1/(d N:ℝ))/(2*((99:ℝ)+1)^2)
    have hd : (0:ℝ) < d N := by exact_mod_cast (PairScale.parameters hN).1
    have hc : 0 < c := div_pos (mul_pos (by norm_num) (one_div_pos.mpr hd)) (by norm_num)
    apply PairRiskCore.gap (A true) out simOut (1/100) (collision N B) (density N)
      (heavy N) c (E ask) D (fun w : W => G (g N) w.1) (collisionBound ask) Dsmall
    · have stable (w : NearSimulation.World (n N)) (e e' : Equiv.Perm (Fin (n N))) (z : Noise (n N) (d N))
           (h : ∀ i : Fin (n N), (e.symm i).val < m N ↔ (e'.symm i).val < m N) :
           (simOut ((w,e),z)).1.weight = (simOut ((w,e'),z)).1.weight := by
        exact congrArg (fun tr => (dec tr).1.weight)
          (PairAdaptive.same_trace_F 99 (t N) (m N) w e e' z (capped ask B) R h)
      have H := PairHiddenMass.mass_tail (g N) (m N) par.rows.2.1 par.rows.2.2
        (par.rows.1.trans_le par.rows.2.1) (fun w : W => (simOut w).1.weight)
        (fun w i => (simOut w).1.nonneg i) (fun w => (simOut w).1.total) stable c hc
      have eq : (g N:ℝ)/((m N:ℝ)*c) = heavy N := by
        have hm : (0:ℝ)<m N := by exact_mod_cast (par.rows.1.trans_le par.rows.2.1)
        change (g N:ℝ)/((m N:ℝ)*((99:ℝ)*(1/(d N:ℝ))/(2*((99:ℝ)+1)^2))) =
          (g N:ℝ)*(d N:ℝ)/(m N:ℝ)*(20000/99:ℝ)
        field_simp [hm.ne', hd.ne']
        ring
      simpa only [eq] using H
    · intro w hw
      exact congrArg dec (same ask w hw true)
    · intro w hw good
      exact PairBoardFacts.gap_mass (t N) w (by decide : 0 < 99) par.distinct.le
        par.terminal hu par.rows.1 par.rows.2.1 hg (densityGood w hw) hs
        (out w).1 (out w).2 good

#print axioms certificates
end
end Paper01.PairDeterministic
