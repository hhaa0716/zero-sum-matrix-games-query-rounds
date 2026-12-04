import PairRiskCore
import PairBoardFacts
import PairCouple
import PairHiddenMass
import PairExpected
import NoiseWorld

/-! Deterministic value and gap counts on a parametrized 99-layer board.
The only distributional input is the collision bound for the specified
rule. Separate lemmas discharge density and hidden terminal mass. -/
namespace Paper01.PairGeneralDeterministic

open Finset Adaptive NearSimulation PairBase NearModel
open BinaryReduction
open scoped Classical
noncomputable section

def density (n d g : ℕ) : ℝ := (n:ℝ)*Real.exp (-(g:ℝ)/(2*(d:ℝ)^2))
def heavy (d m g : ℕ) : ℝ := (g:ℝ)*d/m*(20000/99:ℝ)

theorem certificates {n d : ℕ} [NeZero n] [NeZero d] (t : ℕ → ℕ)
    (m g R B : ℕ) (β : ℝ) (hR : R≤200) (hrn : 99≤n) (hd : 4≤d)
    (hg : 0<g) (hgm : g≤m) (hmn : m≤n) (hu : 0<t 99) (hun : t 99<n)
    (nested : ∀ a b, a≤b → b≤99 → t b≤t a)
    (collisionBound : ∀ ask : Rule (Cell n) ℚ,
      ((PairAdaptive.badWorlds (d:=d) 99 t m g ask B).card:ℝ) ≤ β * Fintype.card (PairBase.World n d)) :
    PairExpected.HardAt .value (1/200) R B
      (fun z : Bool × PairBase.World n d => board 99 t m g z.1 z.2)
      (1/2 + β + density n d g) ∧
    PairExpected.HardAt .gap (1/100) R B (board (n:=n) (d:=d) 99 t m g true)
      (β + density n d g + heavy d m g) := by
  classical
  let W := PairBase.World n d
  let A := board (n:=n) (d:=d) 99 t m g
  let D := univ.filter (fun w : W => ¬ goodBackground g w)
  let E (ask : Rule (Cell n) ℚ) := PairAdaptive.badWorlds (d:=d) 99 t m g ask B
  let sim (ask : Rule (Cell n) ℚ) (w : W) :=
    run (capped ask B) (PairAdaptive.sim 99 t m w) R
  let realTrace (ask : Rule (Cell n) ℚ) (bit : Bool) (w : W) :=
    run (capped ask B) (fun _ q => A bit w q.1 q.2) R

  have Dsmall : (D.card:ℝ) ≤ density n d g * Fintype.card W :=
    Full201.Noise.bad_density_hoeffding (hgm.trans hmn) hd
  have densityGood (w : W) (hw : w ∉ D) : goodBackground g w := by
    by_contra h
    exact hw (mem_filter.mpr ⟨mem_univ _,h⟩)
  have same (ask) (w : W) (hw : w ∉ E ask) (bit : Bool) :
      sim ask w = realTrace ask bit w :=
    PairAdaptive.agrees nested hu hgm ask B R hR w hw bit
  have hs : (1/100:ℝ) ≤ 1/((99:ℝ)+1) := by norm_num
  change PairExpected.HardAt .value (1/200) R B (fun z : Bool × W => A z.1 z.2)
    (1/2 + β + density n d g) ∧
    PairExpected.HardAt .gap (1/100) R B (A true)
      (β + density n d g + heavy d m g)
  constructor
  · intro ask dec
    let out (bit : Bool) (w : W) := dec (realTrace ask bit w)
    rw [show (1/200:ℝ) = (1/100)/2 by norm_num]
    apply PairRiskCore.value_disjoint A out _ _ _ (E ask) D (collisionBound ask) Dsmall
    · intro w hw
      exact congrArg dec ((same ask w hw false).symm.trans (same ask w hw true))
    · intro w hw z
      exact PairBoardFacts.separated t w (by decide : 0 < 99) hrn
        hu hun hg hgm (hgm.trans hmn) (densityGood w hw) hs z
  · intro ask dec
    let out (w : W) := dec (realTrace ask true w)
    let simOut (w : W) := dec (sim ask w)
    let c := (99:ℝ)*(1/(d:ℝ))/(2*((99:ℝ)+1)^2)
    have hdpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0<d)
    have hc : 0 < c := by dsimp [c]; positivity
    apply PairRiskCore.gap (A true) out simOut (1/100) β (density n d g)
      (heavy d m g) c (E ask) D (fun w : W => G g w.1) (collisionBound ask) Dsmall
    · have stable (w : NearSimulation.World n) (e e' : Equiv.Perm (Fin n)) (z : Noise n d)
           (h : ∀ i : Fin n, (e.symm i).val < m ↔ (e'.symm i).val < m) :
           (simOut ((w,e),z)).1.weight = (simOut ((w,e'),z)).1.weight := by
        exact congrArg (fun tr => (dec tr).1.weight)
          (PairAdaptive.same_trace_F 99 t m w e e' z (capped ask B) R h)
      have H := PairHiddenMass.mass_tail g m hgm hmn
        (hg.trans_le hgm) (fun w : W => (simOut w).1.weight)
        (fun w i => (simOut w).1.nonneg i) (fun w => (simOut w).1.total) stable c hc
      have eq : (g:ℝ)/((m:ℝ)*c) = heavy d m g := by
        have hm : (0:ℝ)<m := by exact_mod_cast (hg.trans_le hgm)
        dsimp [c, heavy]
        field_simp
        ring
      simpa only [eq] using H
    · intro w hw
      exact congrArg dec (same ask w hw true)
    · intro w hw good
      exact PairBoardFacts.gap_mass t w (by decide : 0 < 99) hrn
        hu hun hg hgm (hgm.trans hmn) (densityGood w hw) hs
        (out w).1 (out w).2 good
#print axioms certificates
end
end Paper01.PairGeneralDeterministic
