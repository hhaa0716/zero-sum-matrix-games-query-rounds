import FiniteImageLaw
import GroupedDraws

/-! A group survey uses one common finite alphabet at every history.
The probability law changes with the current groups. Its outcomes encode
the exact distinct physical row sets read by each group. -/
namespace Paper01.Upper.GroupedSurveyCode
open Finset Paper01.DrawCounts GroupedRowDraw
open scoped Classical

variable {n H N : ℕ}
abbrev Tag (n H : ℕ) := Fin H → Finset (Fin n)

def encode (G : Fin H → Finset (Fin n)) (w : GroupedDraws.Survey G N) : Tag n H :=
  fun h => readRows (G h) (w h)

/-- For zero-mass labels that exceed a group's allowance or name other rows,
the executor makes no query to that group. -/
def readGroup (G : Fin H → Finset (Fin n)) (N : ℕ) (q : Tag n H) (h : Fin H) :=
  if q h ⊆ G h ∧ (q h).card ≤ N then q h else ∅

theorem readGroup_encode (G : Fin H → Finset (Fin n)) (w : GroupedDraws.Survey G N) (h : Fin H) :
    readGroup G N (encode G w) h = readRows (G h) (w h) := by
  simp [readGroup, encode, readRows_subset, readRows_card]

theorem readGroup_card (G : Fin H → Finset (Fin n)) (q : Tag n H) (h : Fin H) :
    (readGroup G N q h).card ≤ N := by
  unfold readGroup
  split
  · exact ‹_ ∧ _›.2
  · simp

def queried (G : Fin H → Finset (Fin n)) (N : ℕ) (q : Tag n H) :=
  univ.biUnion (readGroup G N q)

theorem queried_card (G : Fin H → Finset (Fin n)) (q : Tag n H) :
    (queried G N q).card ≤ H*N := by
  simpa [queried] using card_biUnion_le_card_mul univ (readGroup G N q) N
    (fun h _ => readGroup_card G q h)

noncomputable def prob (G : Fin H → Finset (Fin n)) (N : ℕ) : Tag n H → ℝ :=
  FiniteImageLaw.mass (GroupedDraws.law G) (encode (N := N) G)

theorem prob_nonneg (G : Fin H → Finset (Fin n)) (N : ℕ) (q : Tag n H) :
    0 ≤ prob G N q :=
  FiniteImageLaw.nonneg _ _ (GroupedDraws.law_nonneg G) q

theorem prob_total (G : Fin H → Finset (Fin n)) (N : ℕ) : ∑ q, prob G N q = 1 :=
  FiniteImageLaw.total _ _ (GroupedDraws.law_total G N)

/-- Exactly the event needed by the subsequent matrix solver. It quantifies
over the candidates for *every* group, including those chosen after this
batch. -/
def Good (A : Fin n → Fin n → ℝ) (G : Fin H → Finset (Fin n)) (N : ℕ)
    (v δ η : ℝ) (q : Tag n H) :=
  ∀ h, Covers A (G h) (readGroup G N q h) v δ η

theorem failure [NeZero n] (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (G : Fin H → Finset (Fin n)) (v : ℝ) {δ η ξ : ℝ} (hd : 0 < δ) (hη : 0 < η)
    (hξ : 0 < ξ) (hN : N = rowDraws n (netSize n δ) η ξ) :
    ∑ q ∈ univ.filter (fun q => ¬ Good A G N v δ η q), prob G N q ≤ H * ξ := by
  classical
  let tested (q : Tag n H) := ¬ Good A G N v δ η q
  have imageLaw := FiniteImageLaw.event (GroupedDraws.law G) (encode (N := N) G) tested
  refine (Eq.trans ?_ imageLaw).le.trans ?_
  · apply sum_congr
    · ext q
      simp only [mem_filter, mem_univ, true_and]
      rfl
    · intro _ _
      rfl
  · apply le_trans _ (GroupedDraws.survey_failure A hA G v hd hη hξ hN)
    apply le_of_eq
    apply sum_congr
    · ext w
      simp only [mem_filter, mem_univ, true_and]
      simp only [tested, Good, readGroup_encode, GroupedDraws.AllCover]
    · intro _ _
      rfl

#print axioms failure
#print axioms queried_card
end Paper01.Upper.GroupedSurveyCode
