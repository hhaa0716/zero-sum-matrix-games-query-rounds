import W4See
import W4Walk

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)
variable {P} {J t k : ℕ} {I : Type}

structure Frame (A : I → Board n) (x : I → Match P) (k : ℕ) (K : ℕ) where
  y : I → Match P
  area : Box n
  scan : I → Box n
  fill : I → Box n
  count : area.card ≤ k*(K+1)
  path : ∀ i, Walk P (A i) (x i) k (y i)
  sub : ∀ i, scan i ⊆ fill i
  bill : ∀ i, (x i).cost + (fill i).card ≤ (y i).cost
  first : ∀ i j R, area ⊆ R → sameOn (A i) (A j) (rectangle R) → partialView R (y i) (y j)
  second : ∀ i j, sameOn (A i) (A j) (rectangle area) → scan i = scan j
  third : ∀ i j, sameOn (A i) (A j) (rectangle area) → sameOn (A i) (A j) (scan i) →
    light (y i) (y j) ∧ fill i = fill j
  final : ∀ i j, sameOn (A i) (A j) (rectangle area) → sameOn (A i) (A j) (fill i) →
    see P (y i) = see P (y j)

variable {K : ℕ} {A : I → Board n} {x : I → Match P}

omit [NeZero n] in
def Frame.empty (A : I → Board n) (x : I → Match P) (K : ℕ)
    (u : ∀ i j, see P (x i) = see P (x j)) : Frame A x 0 K where
  y := x
  area := ∅
  scan _ := ∅
  fill _ := ∅
  count := by simp
  path _ := .start
  sub _ := Subset.rfl
  bill _ := by simp
  first i j _ _ _ l _ := congrFun (congrArg ShowGame.labels (u i j)) l
  second _ _ _ := rfl
  third i j _ _ := by
    refine ⟨fun l => ?_,rfl⟩
    have e : ((x i).X l).seen=((x j).X l).seen := congrFun (congrArg ShowGame.labels (u i j)) l
    exact ⟨seen_on e,congrArg View.r e⟩
  final i j _ _ := u i j

omit [NeZero n] in
theorem smaller {R T : Box n} (h : R ⊆ T) : rectangle R ⊆ rectangle T :=
  fun _ hu => mem_product.mpr
    ⟨image_mono Prod.fst h (mem_product.mp hu).1,image_mono Prod.snd h (mem_product.mp hu).2⟩

omit [NeZero n] in
theorem Frame.predict {U : BlockParam P} {v : ShowGame n} (F : Frame A x k K) (L : Box n) (f : I → Cell n)
    (know : ∀ i j, (∀ c ∈ L, accept U v (see P (F.y i)) c = accept U v (see P (F.y j)) c) →
      f i=f j) (i j : I) (e : sameOn (A i) (A j) (rectangle (F.area ∪ L))) : f i=f j :=
  know i j (fun c hc =>
    (F.first i j _ subset_union_left e).ratio U v c (mem_union_right _ hc))

#print axioms Frame.empty
#print axioms Frame.predict
end
end Thin

