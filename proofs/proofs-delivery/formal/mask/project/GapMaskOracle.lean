import AdaptiveTranscript
import Mathlib

/-! Counting the binary masks distinguishable by actual batched paid-entry
transcripts. Public replies and repeated addresses give no new bits. -/
namespace Paper01.GapMaskOracle
open Adaptive Finset
open scoped Classical
noncomputable section
variable {I C A : Type*} [Fintype I]

abbrev Mask (I : Type*) := I → Bool

def history (ask : Rule C A) (board : Mask I → C → A) (R : ℕ) (u : Mask I) :=
  run ask (fun _ => board u) R

/-- All hidden labels addressed in the actual transcript, counted only once. -/
def seen (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (R : ℕ) (u : Mask I) : Finset I := by
  classical
  exact univ.filter fun i => ∃ j < R, ∃ c ∈ ask j (history ask board j u), addr c = some i

/-- The oracle on each cell depends on at most its publicly designated bit. -/
def Local (board : Mask I → C → A) (addr : C → Option I) : Prop :=
  ∀ u v c, (∀ i, addr c = some i → u i = v i) → board u c = board v c

theorem history_eq (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (u v : Mask I)
    (agree : ∀ i ∈ seen ask board addr R u, u i = v i) :
    history ask board R u = history ask board R v := by
  classical
  apply run_eq_on_simulated_queries
  intro j hj c hc
  apply locality
  intro i hi
  apply agree
  exact mem_filter.mpr ⟨mem_univ _,j,hj,c,hc,hi⟩

private theorem fiber_size (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (u : Mask I) :
    2^(Fintype.card I - (seen ask board addr R u).card) ≤
      (univ.filter fun v : Mask I => history ask board R u = history ask board R v).card := by
  classical
  let s := seen ask board addr R u
  let T := univ.filter fun v : Mask I => history ask board R u = history ask board R v
  let patch (g : (↥(sᶜ)) → Bool) (i : I) : Bool := if hi : i ∈ sᶜ then g ⟨i,hi⟩ else u i
  have ht (g : (↥(sᶜ)) → Bool) : patch g ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,history_eq ask board addr locality R u _ ?_⟩
    intro i hi
    have h : i ∉ sᶜ := by simpa using hi
    change u i = dite _ _ _
    rw [dif_neg h]
  let f (g : (↥(sᶜ)) → Bool) : T := ⟨patch g,ht g⟩
  have inject : Function.Injective f := by
    intro g h eq
    funext i
    have hz := congrFun (congrArg Subtype.val eq) i.val
    change patch g i = patch h i at hz
    simp only [patch, dif_pos i.property] at hz
    exact hz
  have bound := Fintype.card_le_of_injective f inject
  rw [Fintype.card_coe] at bound
  simpa [s] using bound

/-- Weighted transcript packing. The query budget need hold only on
successful runs. k counts unknown independent bits still unrevealed there. -/
theorem packing (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (S : Finset (Mask I)) (k : ℕ)
    (missing : ∀ u ∈ S, k ≤ Fintype.card I - (seen ask board addr R u).card)
    (recover : ∀ u ∈ S, ∀ v ∈ S, history ask board R u = history ask board R v → u = v) :
    S.card * 2^k ≤ 2^(Fintype.card I) := by
  classical
  let rel (u v : Mask I) := history ask board R u = history ask board R v
  have bound : S.card * 2^k ≤ (univ : Finset (Mask I)).card * 1 := by
    apply card_mul_le_card_mul rel
    · intro u hu
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (missing u hu)).trans
        (fiber_size ask board addr locality R u)
    · intro v _
      apply card_le_one.mpr
      intro a ha b hb
      rw [mem_bipartiteBelow] at ha hb
      exact recover a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  simpa using bound

theorem success_count (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (locality : Local board addr) (R : ℕ) (S : Finset (Mask I)) (q : ℕ)
    (cap : ∀ u ∈ S, (seen ask board addr R u).card ≤ q)
    (recover : ∀ u ∈ S, ∀ v ∈ S, history ask board R u = history ask board R v → u = v) :
    S.card ≤ 2^q := by
  classical
  have pk := packing ask board addr locality R S (Fintype.card I - q)
    (fun u hu => Nat.sub_le_sub_left (cap u hu) _) recover
  by_cases h : q ≤ Fintype.card I
  · have eq : 2^Fintype.card I = 2^q * 2^(Fintype.card I-q) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [eq] at pk
    exact Nat.le_of_mul_le_mul_right pk (by positivity)
  · exact (by simpa using S.card_le_univ : S.card ≤ 2^Fintype.card I).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- Distinct hidden labels never exceed the original total paid-query count. -/
theorem seen_le_paid (ask : Rule C A) (board : Mask I → C → A) (addr : C → Option I)
    (R : ℕ) (u : Mask I) :
    (seen ask board addr R u).card ≤ queryCount (history ask board R u) := by
  classical
  let lines (j : ℕ) := ask j (history ask board j u)
  let block (j : ℕ) := ((lines j).filterMap addr).toFinset
  have sub : seen ask board addr R u ⊆ (range R).biUnion block := by
    intro i hi
    obtain ⟨_, j,hj,c,hc,ha⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,hc,ha⟩)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [history, ← sum_range_batch_lengths]
  apply sum_le_sum
  intro j _
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

#print axioms seen_le_paid
#print axioms packing
#print axioms success_count
end
end Paper01.GapMaskOracle


