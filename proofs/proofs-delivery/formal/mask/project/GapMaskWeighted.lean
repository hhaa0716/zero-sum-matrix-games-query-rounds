import GapMaskAdaptive

/-! A random payoff board retains its independent bits on any unread set of
cells chosen from the realized transcript, even if the set varies by leaf.
Only the bits in that chosen set must be recoverable on a successful input. -/
namespace Paper01.GapMaskWeighted
open Adaptive GapMaskOracle Finset
open scoped Classical
noncomputable section
variable {I C A : Type*} [Fintype I]

/-- The entire success-weighted exponential moment of the unread target
size is at most one under the uniform random board. -/
theorem packing (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (D : Transcript C A → Finset I)
    (S : Finset (Mask I))
    (recover : ∀ u ∈ S, ∀ v ∈ S, history ask board R u = history ask board R v →
      ∀ i ∈ D (history ask board R u), u i = v i) :
    ∑ u ∈ S, 2 ^ (D (history ask board R u) \ seen ask board addr R u).card
      ≤ 2^(Fintype.card I) := by
  classical
  let h := history ask board R
  let rel (u v : Mask I) := h u = h v ∧ ∀ i ∉ D (h u), u i = v i
  have fiber (u : Mask I) : 2 ^ (D (h u) \ seen ask board addr R u).card ≤
      ((univ : Finset (Mask I)).bipartiteAbove rel u).card := by
    let F := D (h u) \ seen ask board addr R u
    let T := (univ : Finset (Mask I)).bipartiteAbove rel u
    let patch (g : ↥F → Bool) (i : I) : Bool := if hi : i ∈ F then g ⟨i,hi⟩ else u i
    have ht (g : ↥F → Bool) : patch g ∈ T := by
      change patch g ∈ (univ : Finset (Mask I)).bipartiteAbove rel u
      rw [mem_bipartiteAbove]
      refine ⟨mem_univ _, ?_, ?_⟩
      · apply history_eq ask board addr locality
        intro i hi
        have no : i ∉ F := fun m => (mem_sdiff.mp m).2 hi
        simp only [patch,dif_neg no]
      · intro i hi
        have no : i ∉ F := fun m => hi (mem_sdiff.mp m).1
        simp only [patch,dif_neg no]
    let f (g : ↥F → Bool) : T := ⟨patch g,ht g⟩
    have inject : Function.Injective f := by
      intro g g' eq
      funext i
      have hz := congrFun (congrArg Subtype.val eq) i.val
      change patch g i = patch g' i at hz
      simpa only [patch,dif_pos i.property] using hz
    have card := Fintype.card_le_of_injective f inject
    rw [Fintype.card_coe] at card
    have large : 2^F.card ≤ T.card := by simpa using card
    exact large
  have unique : ∀ w ∈ (univ : Finset (Mask I)), (S.bipartiteBelow rel w).card ≤ 1 := by
    intro w _
    apply card_le_one.mpr
    intro a ha b hb
    rw [mem_bipartiteBelow] at ha hb
    have A := ha
    have B := hb
    have same := A.2.1.trans B.2.1.symm
    have inside := recover a A.1 b B.1 same
    funext i
    by_cases hi : i ∈ D (h a)
    · exact inside i hi
    · have hb' : i ∉ D (h b) := by rw [← same]; exact hi
      exact (A.2.2 i hi).trans (B.2.2 i hb').symm
  calc
    _ ≤ ∑ u ∈ S, ((univ : Finset (Mask I)).bipartiteAbove rel u).card :=
      sum_le_sum (fun u _ => fiber u)
    _ = ∑ w : Mask I, (S.bipartiteBelow rel w).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ _w : Mask I, 1 := sum_le_sum unique
    _ = _ := by simp

#print axioms packing
end
end Paper01.GapMaskWeighted


