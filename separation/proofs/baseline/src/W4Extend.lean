import W4Frame

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)
variable {P} {J t k : ℕ} {I : Type}
variable {K : ℕ} {A : I → Board n} {x : I → Match P}

omit [NeZero n] in
def Frame.grow (F : Frame A x k K) (L : Box n) (hl : L.card ≤ K+1)
    (d : I → Act n) (mem : ∀ i, (d i).1 ∈ L)
    (win : ∀ i j, sameOn (A i) (A j) (rectangle (F.area ∪ L)) → d i=d j) :
    Frame A x (k+1) K where
  y i := next P (A i) (F.y i) (d i)
  area := F.area ∪ L
  scan i := F.scan i ∪ probe (see P (F.y i)) (d i)
  fill i := F.fill i ∪ readset (see P (F.y i)) (d i)
  count := by rw [Nat.succ_mul];exact (card_union_le ..).trans (Nat.add_le_add F.count hl)
  path i := (F.path i).move (d i)
  sub i := by
    apply union_subset_union (F.sub i)
    unfold probe
    split
    · exact Subset.rfl
    exact empty_subset _
  bill i := by
    have e := card_union_le (F.fill i) (readset (see P (F.y i)) (d i))
    have g := F.bill i
    simp only [next]
    omega
  first i j R u e := by
    rw [← win i j (e.restrict (smaller u))]
    exact (F.first i j R (Subset.trans subset_union_left u) e).move (d i)
      (u (mem_union_right _ (mem i))) e
  second i j e := by
    have b := F.second i j (e.restrict (smaller subset_union_left))
    rw [b,win i j e,probe_eq (F.y i) (F.y j)]
  third i j e q := by
    have v := e.restrict (smaller (show F.area ⊆ F.area ∪ L from subset_union_left))
    obtain ⟨a,b⟩ := F.third i j v (q.restrict subset_union_left)
    rw [←win i j e,b,a.read]
    exact ⟨a.move (d i) (q.restrict subset_union_right),rfl⟩
  final i j e q := by
    have v := e.restrict (smaller (show F.area ⊆ F.area ∪ L from subset_union_left))
    rw [←win i j e]
    exact known P _ _ _ _ _ (F.final i j v (q.restrict subset_union_left))
      (q.restrict subset_union_right)

omit [NeZero n] in
def Frame.queries (F : Frame A x k K) (i : I) (j : ℕ) :=
  if j = 0 then rectangle F.area else
  if j = 1 then F.scan i else F.fill i \ F.scan i

omit [NeZero n] in
theorem Frame.causal (F : Frame A x k K) (d : ℕ) (i j : I)
    (e : ∀ l<d, sameOn (A i) (A j) (F.queries i l)) : F.queries i d = F.queries j d := by
  unfold queries
  by_cases h : d=0
  · simp [h]
  have a : sameOn (A i) (A j) (rectangle F.area) := e 0 (by omega)
  rw [F.second i j a]
  by_cases y : d=1
  · simp [y]
  have b : sameOn (A i) (A j) (F.scan i) := e 1 (by omega)
  rw [(F.third i j a b).2]

omit [NeZero n] in
theorem Frame.observed (F : Frame A x k K) (i j : I)
    (e : ∀ l<3, sameOn (A i) (A j) (F.queries i l)) : see P (F.y i) = see P (F.y j) := by
  apply F.final i j (e 0 (by decide))
  intro c hc
  by_cases h : c ∈ F.scan i
  · exact e 1 (by decide) c h
  exact e 2 (by decide) c (mem_sdiff.mpr ⟨hc,h⟩)

omit [NeZero n] in
theorem Frame.paid (F : Frame A x k K) (i : I) :
    (x i).cost + (∑ j ∈ range 3, (F.queries i j).card) ≤ (F.y i).cost + (rectangle F.area).card := by
  have a := F.bill i
  have b := card_sdiff_add_card_eq_card (F.sub i)
  simp [queries,sum_range_succ]
  omega

#print axioms Frame.grow
#print axioms Frame.causal
#print axioms Frame.paid
end
end Thin

