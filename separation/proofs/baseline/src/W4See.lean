import W4Base
import S4Base

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)
variable {P} {J t k : ℕ} {I : Type}

abbrev Box (n : ℕ) := Finset (Cell n)
def rectangle (R : Box n) := R.image Prod.fst ×ˢ R.image Prod.snd
def inside (R : Box n) (i : Label n) :=
  if i.1 then i.2 ∈ R.image Prod.fst else i.2 ∈ R.image Prod.snd
def sameOn (A B : Board n) (R : Box n) := ∀ c ∈ R, A c=B c
def partialView (R : Box n) (x y : Match P) :=
  ∀ i, inside R i → (x.X i).seen = (y.X i).seen
def light (x y : Match P) :=
  ∀ i, (x.X i).on = (y.X i).on ∧ (x.X i).r = (y.X i).r
def probe (v : ShowGame n) (d : Act n) : Box n :=
  if d.2 then readset v d else ∅

omit [NeZero n] in
theorem sameOn.restrict {A B : Board n} {R T : Box n} (u : sameOn A B R)
    (h : T ⊆ R) : sameOn A B T := fun _ hc => u _ (h hc)
omit [NeZero n] in
theorem sameOn.gains {A B : Board n} (d : Act n) (v : ShowGame n)
    (u : sameOn A B (readset v d)) (i : Label n) (e : d.2=true) :
    gain A d.1 i = gain B d.1 i := by
  have h : hit d.1 i ∈ readset v d := by
    unfold readset
    rw [if_pos e]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  simp only [gain,play_eq (u _ h),play_eq (u _ (mem_insert_self ..))]
omit [NeZero n] in
theorem partialView.ratio {R : Box n} {x y : Match P} (u : partialView R x y)
    (U : BlockParam P) (v : ShowGame n) (c : Cell n) (hc : c ∈ R) :
    accept U v (see P x) c = accept U v (see P y) c := by
  have f := u (true,c.1) (show c.1 ∈ R.image Prod.fst from mem_image_of_mem _ hc)
  have g := u (false,c.2) (show c.2 ∈ R.image Prod.snd from mem_image_of_mem _ hc)
  simp only [accept,mass,see,f,g]
  rfl
omit [NeZero n] in
theorem partialView.move {R : Box n} {x y : Match P} {A B : Board n}
    (u : partialView R x y) (d : Act n) (hd : d.1 ∈ R)
    (e : sameOn A B (rectangle R)) : partialView R (next P A x d) (next P B y d) := by
  intro i hi
  apply seen_next (u i hi)
  intro _
  have r := mem_image_of_mem Prod.fst hd
  have c := mem_image_of_mem Prod.snd hd
  have h : hit d.1 i ∈ rectangle R := by
    unfold inside at hi
    unfold hit
    split_ifs at hi ⊢
    · exact mem_product.mpr ⟨hi,c⟩
    · exact mem_product.mpr ⟨r,hi⟩
  have a : d.1 ∈ rectangle R := mem_product.mpr ⟨r,c⟩
  simp only [gain,play_eq (e _ h),play_eq (e _ a)]

omit [NeZero n] in
theorem light.read {x y : Match P} (u : light x y) (d : Act n) :
    readset (see P x) d = readset (see P y) d := by
  have h : active (see P x) = active (see P y) := by
    ext i
    rw [active,active,mem_filter,mem_filter]
    simp only [see,State.seen,(u i).1]
  rw [readset,readset,h]

omit [NeZero n] in
theorem light.move {x y : Match P} {A B : Board n} (u : light x y)
    (d : Act n) (e : sameOn A B (probe (see P x) d)) :
    light (next P A x d) (next P B y d) := by
  intro i
  have k : estimate P.p (gain A d.1 i) d.2 = estimate P.p (gain B d.1 i) d.2 := by
    by_cases h : d.2=true
    · rw [probe,if_pos h] at e
      rw [e.gains d _ i h]
    simp [estimate,h]
  simp only [next,step,k,(u i).1,(u i).2,and_self]

omit [NeZero n] in
theorem probe_eq (x y : Match P) (d : Act n) :
    probe (see P x) d = probe (see P y) d := by
  by_cases e : d.2=true
  · simp [probe,e,readset]
  simp [probe,e]

#print axioms light.move
#print axioms partialView.move
#print axioms partialView.ratio
end
end Thin

