import NearSamplingRows
import Mathlib.Logic.Equiv.Fintype

/-! Uniform column permutations realize successive uniform nested subsets.
Even fixing every ordered label outside the current cap leaves equal counts
for all next subsets of the prescribed size. -/
namespace Paper01.NearSamplingNested

open Finset Paper01.NearSamplingRows
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem perm_inside (C U V : Finset α) (hu : U ⊆ C) (hv : V ⊆ C)
    (heq : U.card = V.card) :
    ∃ e : Equiv.Perm α, U.map e.toEmbedding = V ∧ ∀ x ∉ C, e x = x := by
  let p := fun x : α => x ∈ C
  have hu' : ∀ x ∈ U, p x := fun _ hx => hu hx
  have hv' : ∀ x ∈ V, p x := fun _ hx => hv hx
  have huCard : (U.subtype p).card = U.card := by
    simpa only [card_map] using congrArg Finset.card (subtype_map_of_mem hu')
  have hvCard : (V.subtype p).card = V.card := by
    simpa only [card_map] using congrArg Finset.card (subtype_map_of_mem hv')
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_map_finset_eq (U.subtype p) (V.subtype p)
    ((huCard.trans heq).trans hvCard.symm)
  let e := Equiv.Perm.ofSubtype g
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ (by simp [heq]), ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    let z : Subtype p := ⟨x,hu' _ hx⟩
    have hz : z ∈ U.subtype p := mem_subtype.mpr hx
    have hz' : g z ∈ V.subtype p := hg ▸ mem_map_of_mem g.toEmbedding hz
    change e x ∈ V
    rw [show e x = (g z).val from Equiv.Perm.ofSubtype_apply_of_mem g (hu' _ hx)]
    exact mem_subtype.mp hz'
  · intro x hx
    exact Equiv.Perm.ofSubtype_apply_of_not_mem g hx

def labels (ranks : Finset α) (w : Equiv.Perm α) : Finset α :=
  ranks.map w.toEmbedding

noncomputable def completions (C T : Finset α) (w : Equiv.Perm α) (U : Finset α) :=
  (fiber Cᶜ w).filter (fun w' => labels T w' = U)

theorem equal_counts (C T U V : Finset α) (base : Equiv.Perm α)
    (hu : U ⊆ labels C base) (hv : V ⊆ labels C base) (heq : U.card = V.card) :
    (completions C T base U).card = (completions C T base V).card := by
  obtain ⟨e,hm,fix⟩ := perm_inside (labels C base) U V hu hv heq
  have fixed (i : α) (hi : i ∈ Cᶜ) : e (base i) = base i := by
    apply fix
    rintro hx
    obtain ⟨j,hj,hij⟩ := mem_map.mp hx
    exact (mem_compl.mp hi) (base.injective hij ▸ hj)
  apply Finset.card_equiv (Equiv.mulLeft e)
  intro w
  change w ∈ (fiber Cᶜ base).filter _ ↔ e*w ∈ (fiber Cᶜ base).filter _
  simp only [mem_filter, mem_fiber]
  apply and_congr
  · constructor
    · intro h i hi
      exact (congrArg e (h i hi)).trans (fixed i hi)
    · intro h i hi
      exact e.injective ((h i hi).trans (fixed i hi).symm)
  · have comp : labels T (e*w) = (labels T w).map e.toEmbedding := by
      unfold labels
      rw [map_map]
      rfl
    rw [comp, ← hm]
    exact Finset.map_inj.symm

private theorem same_cap (C : Finset α) (base w : Equiv.Perm α) (hw : w ∈ fiber Cᶜ base) :
    labels C w = labels C base := by
  apply Finset.eq_of_subset_of_card_le _ (by simp [labels])
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have hz : base.symm (w x) ∈ C := by
    by_contra hno
    have hfix := (mem_fiber ..).mp hw (base.symm (w x)) (mem_compl.mpr hno)
    have he : base.symm (w x) = x := w.injective (hfix.trans (base.apply_symm_apply _))
    exact hno (he.symm ▸ hx)
  exact mem_map.mpr ⟨_,hz,base.apply_symm_apply _⟩

/-- Every next subset is one out of exactly `choose |C| |T|` equiprobable
possibilities, conditional on the *ordered* exterior of C. -/
theorem exact_count (C T U : Finset α) (base : Equiv.Perm α) (hTC : T ⊆ C)
    (hUC : U ⊆ labels C base) (hUT : U.card = T.card) :
    (completions C T base U).card * (C.card.choose T.card) = (fiber Cᶜ base).card := by
  let candidates := (labels C base).powersetCard T.card
  have hall : (↑(fiber Cᶜ base) : Set (Equiv.Perm α)).MapsTo (labels T) candidates := by
    intro w hw
    apply mem_powersetCard.mpr
    refine ⟨?_, by simp [labels]⟩
    rw [← same_cap C base w hw]
    exact Finset.map_subset_map.mpr hTC
  have hsum := card_eq_sum_card_fiberwise hall
  symm
  calc
    _ = ∑ V ∈ candidates, (completions C T base V).card := hsum
    _ = ∑ _V ∈ candidates, (completions C T base U).card := by
      apply sum_congr rfl
      intro V hV
      obtain ⟨hV',hsize⟩ := mem_powersetCard.mp hV
      exact equal_counts C T V U base hV' hUC (hsize.trans hUT.symm)
    _ = _ := by simp [candidates,labels,Nat.mul_comm]

theorem nested_prefix_count {n : ℕ} (base : Equiv.Perm (Fin n)) (s m : ℕ)
    (hsm : s ≤ m) (hmn : m ≤ n) (U : Finset (Fin n))
    (hu : U ⊆ labels (NearSamplingRows.prefix n m) base) (hc : U.card = s) :
    (completions (NearSamplingRows.prefix n m) (NearSamplingRows.prefix n s) base U).card *
      m.choose s = (fiber (NearSamplingRows.prefix n m)ᶜ base).card := by
  have hsub : NearSamplingRows.prefix n s ⊆ NearSamplingRows.prefix n m :=
    fun x hx => (mem_prefix x).mpr (((mem_prefix x).mp hx).trans_le hsm)
  simpa only [prefix_card hmn,prefix_card (hsm.trans hmn)] using
    exact_count _ _ U base hsub hu (hc.trans (prefix_card (hsm.trans hmn)).symm)

/-- An observer may know just the preceding sets, with no ordering of their
columns. Recording more or fewer previous levels is allowed. -/
noncomputable def history (past : Finset (Finset α)) (base : Equiv.Perm α) :=
  univ.filter (fun w : Equiv.Perm α => ∀ D ∈ past, labels D w = labels D base)

theorem history_count (past : Finset (Finset α)) (C T U : Finset α) (base : Equiv.Perm α)
    (hC : C ∈ past) (hprior : ∀ D ∈ past, C ⊆ D) (hTC : T ⊆ C)
    (hUC : U ⊆ labels C base) (hUT : U.card = T.card) :
    ((history past base).filter (fun w => labels T w = U)).card * (C.card.choose T.card) =
      (history past base).card := by
  let W := history past base
  let sig (w : Equiv.Perm α) := fun i : ↥(Cᶜ) => w i.val
  let keys := W.image sig
  let A := W.filter (fun w => labels T w = U)
  have inKeys {w} (hw : w ∈ W) : sig w ∈ keys := mem_image_of_mem _ hw
  have Wsum := card_eq_sum_card_fiberwise (f := sig) (s := W) (t := keys) (fun _ h => inKeys h)
  have Asum := card_eq_sum_card_fiberwise (f := sig) (s := A) (t := keys)
    (fun _ h => inKeys (filter_subset _ _ h))
  have each (u) (hu : u ∈ keys) :
      (A.filter (fun w => sig w = u)).card * (C.card.choose T.card) =
      (W.filter (fun w => sig w = u)).card := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have hb' : ∀ D ∈ past, labels D b = labels D base := (mem_filter.mp hb).2
    have agree (w) : sig w = sig b ↔ w ∈ fiber Cᶜ b := by
      rw [mem_fiber]
      constructor
      · intro e i hi
        exact congrFun e ⟨i,hi⟩
      · intro h
        exact funext (fun i => h i.val i.property)
    have included {w} (hw : w ∈ fiber Cᶜ b) : w ∈ W := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun D hD => ?_⟩
      refine (same_cap D b w ((mem_fiber ..).mpr (fun i hi => ?_))).trans (hb' D hD)
      exact (mem_fiber ..).mp hw i (mem_compl.mpr fun x => (mem_compl.mp hi) (hprior D hD x))
    have whole : W.filter (fun w => sig w = sig b) = fiber Cᶜ b := by
      ext w
      simp only [mem_filter,agree,and_iff_right_iff_imp]
      exact included
    have part : A.filter (fun w => sig w = sig b) = completions C T b U := by
      ext w
      simp only [A,completions,mem_filter,agree]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨included h.1,h.2⟩,h.1⟩⟩
    rw [part,whole]
    exact exact_count C T U b hTC (by rw [hb' C hC]; exact hUC) hUT
  change A.card * _ = W.card
  calc
    _ = (∑ u ∈ keys, (A.filter (fun w => sig w = u)).card) * _ := congrArg (· * _) Asum
    _ = ∑ u ∈ keys, (A.filter (fun w => sig w = u)).card * _ := sum_mul ..
    _ = ∑ u ∈ keys, (W.filter (fun w => sig w = u)).card := sum_congr rfl each
    _ = _ := Wsum.symm

#print axioms history_count

#print axioms nested_prefix_count
end Paper01.NearSamplingNested
