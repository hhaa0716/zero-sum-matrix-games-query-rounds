import GroupedSurveyCode
import DensePrefix

/-! Three successive batches for a grouped iteration of §5. The first
exposes the sanitized survey rows; the second exposes cover columns; the
last reads all empirical dual rows and payoff-estimation columns together. -/
namespace Paper01.Upper.GroupedRoundQueries
open Finset DenseStage
open scoped Classical
noncomputable section
variable {n H N k : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Round (n H N k : ℕ) := GroupedSurveyCode.Tag n H × DensePrefix.Atom n N k

def rows (I : Finset (Fin n)) : Finset (Cell n) := I ×ˢ univ
def cols (J : Finset (Fin n)) : Finset (Cell n) := univ ×ˢ J

def survey (G : Fin H → Finset (Fin n)) (R : ℕ) (q : GroupedSurveyCode.Tag n H) :=
  rows (GroupedSurveyCode.queried G R q)

def cover (c : Fin N → Fin n) := cols (univ.image c)

def empirical (r e : Fin (k+1) → Fin n) :=
  rows (univ.image r) ∪ cols (univ.image e)

def batches (G : Fin H → Finset (Fin n)) (R : ℕ) (w : Round n H N k) :
    List (Finset (Cell n)) :=
  [survey G R w.1, cover w.2.1, empirical w.2.2.1 w.2.2.2]

theorem batch_count (G : Fin H → Finset (Fin n)) (R : ℕ) (w : Round n H N k) :
    (batches G R w).length = 3 := rfl

private theorem addresses {m : ℕ} (f : Fin m → Fin n) : (univ.image f).card ≤ m := by
  simpa only [card_univ, Fintype.card_fin] using (card_image_le (f := f) (s := univ))

theorem query_count (G : Fin H → Finset (Fin n)) (R : ℕ) (w : Round n H N k) :
    ((batches G R w).map card).sum ≤ n*(H*R+N+2*(k+1)) := by
  have surveyBound := GroupedSurveyCode.queried_card (N := R) G w.1
  have coverBound := addresses w.2.1
  have dualBound := addresses w.2.2.1
  have estBound := addresses w.2.2.2
  have he := card_union_le (rows (univ.image w.2.2.1)) (cols (univ.image w.2.2.2))
  simp only [batches, survey, cover, empirical, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  unfold rows cols at he ⊢
  simp only [card_product,card_univ,Fintype.card_fin] at he ⊢
  have h1 := Nat.mul_le_mul_right n surveyBound
  have h2 := Nat.mul_le_mul_left n coverBound
  have h3 := Nat.mul_le_mul_right n dualBound
  have h4 := Nat.mul_le_mul_left n estBound
  calc
    _ ≤ (H*R)*n + (n*N + ((k+1)*n+n*(k+1))) := by omega
    _ = _ := by ring

theorem mem_survey {i j : Fin n} (G : Fin H → Finset (Fin n)) (R : ℕ)
    (q : GroupedSurveyCode.Tag n H) :
    (i,j) ∈ survey G R q ↔ ∃ h, i ∈ GroupedSurveyCode.readGroup G R q h := by
  simp [survey, rows, GroupedSurveyCode.queried]

theorem mem_cover {i j : Fin n} (c : Fin N → Fin n) :
    (i,j) ∈ cover c ↔ ∃ z, c z = j := by simp [cover,cols]

theorem mem_empirical {i j : Fin n} (r e : Fin (k+1) → Fin n) :
    (i,j) ∈ empirical r e ↔ (∃ z, r z = i) ∨ ∃ z, e z = j := by
  simp [empirical,rows,cols]

#print axioms query_count
end
end Paper01.Upper.GroupedRoundQueries
