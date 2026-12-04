import Mathlib

/-! An independently selected outgoing batch, after observing a cached core. -/

namespace Paper01.GapCertQueries
open Finset
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {k : ℕ}

def fullMean (A : ι → κ → ℝ) (q : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, q j * A i j

def emp (A : ι → κ → ℝ) (tags : Fin k → κ) (i : ι) : ℝ :=
  (∑ t, A i (tags t)) / (k : ℝ)

def est (A : ι → κ → ℝ) (I : Finset ι) (J : Finset κ) (q : κ → ℝ)
    (tagsTail tagsAll : Fin k → κ) (i : ι) : ℝ :=
  if i ∈ I then
    (∑ j ∈ J, q j * A i j) + (∑ j ∈ Jᶜ, q j) * emp A tagsTail i
  else emp A tagsAll i

def sampledLabels (r s : Fin k → ι) : Finset ι := univ.image r ∪ univ.image s

def lines (rowTail rowAll : Fin k → ι) (colTail colAll : Fin k → κ) :
    Finset (ι × κ) :=
  (sampledLabels rowTail rowAll ×ˢ univ) ∪ (univ ×ˢ sampledLabels colTail colAll)

/-- All requested addresses are fixed before any answer in this batch. -/
def fresh (I : Finset ι) (J : Finset κ) (rowTail rowAll : Fin k → ι)
    (colTail colAll : Fin k → κ) : Finset (ι × κ) :=
  lines rowTail rowAll colTail colAll \ (I ×ˢ J)

omit [Fintype ι] in
theorem sampledLabels_card (r s : Fin k → ι) : (sampledLabels r s).card ≤ 2*k := by
  calc
    _ ≤ (univ.image r).card + (univ.image s).card := card_union_le _ _
    _ ≤ (univ : Finset (Fin k)).card + (univ : Finset (Fin k)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [two_mul]

theorem fresh_cost (I : Finset ι) (J : Finset κ) (rT rA : Fin k → ι)
    (cT cA : Fin k → κ) :
    (fresh I J rT rA cT cA).card ≤
      2*k*Fintype.card κ + Fintype.card ι*(2*k) := by
  calc
    _ ≤ (lines rT rA cT cA).card := card_le_card sdiff_subset
    _ ≤ ((sampledLabels rT rA) ×ˢ (univ : Finset κ)).card +
        ((univ : Finset ι) ×ˢ (sampledLabels cT cA)).card := card_union_le _ _
    _ ≤ _ := by
      simp only [card_product,card_univ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (sampledLabels_card rT rA))
        (Nat.mul_le_mul_left _ (sampledLabels_card cT cA))

theorem square_cost {n : ℕ} (I J : Finset (Fin n)) (rT rA cT cA : Fin k → Fin n) :
    (fresh I J rT rA cT cA).card ≤ 4*n*k := by
  refine (fresh_cost I J rT rA cT cA).trans_eq ?_
  simp only [Fintype.card_fin]
  ring

def known (I : Finset ι) (J : Finset κ) (rT rA : Fin k → ι) (cT cA : Fin k → κ) :
    Finset (ι × κ) := (I ×ˢ J) ∪ fresh I J rT rA cT cA

theorem known_eq (I : Finset ι) (J : Finset κ) (rT rA : Fin k → ι) (cT cA : Fin k → κ) :
    known I J rT rA cT cA = (I ×ˢ J) ∪ lines rT rA cT cA := by
  ext z
  simp only [known,fresh,mem_sdiff,mem_union]
  tauto

omit [Fintype ι] in
private theorem est_congr (A B : ι → κ → ℝ) (I : Finset ι) (J : Finset κ)
    (q : κ → ℝ) (cT cA : Fin k → κ)
    (core : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j)
    (tail : ∀ i t, A i (cT t) = B i (cT t))
    (all : ∀ i t, A i (cA t) = B i (cA t)) :
    est A I J q cT cA = est B I J q cT cA := by
  funext i
  by_cases hi : i ∈ I
  · simp only [est,if_pos hi,emp]
    congr 1
    · exact sum_congr rfl (fun j hj => by rw [core i hi j hj])
    · rw [show (∑ t, A i (cT t)) = ∑ t, B i (cT t) from
        sum_congr rfl (fun t _ => tail i t)]
  · simp only [est,if_neg hi,emp]
    rw [show (∑ t, A i (cA t)) = ∑ t, B i (cA t) from
      sum_congr rfl (fun t _ => all i t)]

/-- Two matrices with identical paid transcripts produce the same numerical vectors. -/
theorem transcript_congr (A B : ι → κ → ℝ) (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (rT rA : Fin k → ι) (cT cA : Fin k → κ)
    (h : ∀ i j, (i,j) ∈ known I J rT rA cT cA → A i j = B i j) :
    est A I J q cT cA = est B I J q cT cA ∧
    est (fun j i => A i j) J I p rT rA = est (fun j i => B i j) J I p rT rA := by
  simp only [known_eq,lines,mem_union,mem_product,mem_univ,true_and,and_true,
    sampledLabels] at h
  have core (i : ι) (hi : i ∈ I) (j : κ) (hj : j ∈ J) := h i j (Or.inl ⟨hi,hj⟩)
  constructor
  · exact est_congr A B I J q cT cA core
      (fun i t => h _ _ (Or.inr (Or.inr (Or.inl (mem_image.mpr ⟨t,mem_univ _,rfl⟩)))))
      (fun i t => h _ _ (Or.inr (Or.inr (Or.inr (mem_image.mpr ⟨t,mem_univ _,rfl⟩)))))
  · exact est_congr _ _ J I p rT rA (fun j hj i hi => core i hi j hj)
      (fun j t => h _ _ (Or.inr (Or.inl (Or.inl (mem_image.mpr ⟨t,mem_univ _,rfl⟩)))))
      (fun j t => h _ _ (Or.inr (Or.inl (Or.inr (mem_image.mpr ⟨t,mem_univ _,rfl⟩)))))

/-- Decoder takes only the finite vector of observed answers; unknown positions receive zero. -/
def readTable (S : Finset (ι × κ)) (ans : (z : {z // z ∈ S}) → ℝ) (i : ι) (j : κ) : ℝ :=
  if hz : (i,j) ∈ S then ans ⟨(i,j),hz⟩ else 0

theorem decode_exact (A : ι → κ → ℝ) (I : Finset ι) (J : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (rT rA : Fin k → ι) (cT cA : Fin k → κ) :
    let S := known I J rT rA cT cA
    let D := readTable S (fun z => A z.val.1 z.val.2)
    est D I J q cT cA = est A I J q cT cA ∧
    est (fun j i => D i j) J I p rT rA = est (fun j i => A i j) J I p rT rA := by
  dsimp only
  apply transcript_congr
  intro i j hz
  simp [readTable,hz]

#print axioms square_cost
#print axioms decode_exact
end
end Paper01.GapCertQueries
