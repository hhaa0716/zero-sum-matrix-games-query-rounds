import DrawApplications

/-! Section 5. A physical row group is passed to the sampler as a finite
set of original row addresses. Small groups, including the empty group,
are read in full. All that is needed of the selected candidate is its
feasibility on the rows actually queried. -/

namespace Paper01.Upper.GroupedRowDraw
open Finset Paper01.DrawCounts Paper01.RowSampling Paper01.SamplingHit
open scoped Classical

variable {n N : ℕ}

def Covers (A : Fin n → Fin n → ℝ) (G queried : Finset (Fin n)) (v δ η : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j = 1) →
    (∀ i ∈ queried, ∑ j, y j * A i j ≤ v + δ) →
    ((G.filter (fun i => v + 3*δ < ∑ j, y j * A i j)).card : ℝ) ≤ η * G.card

abbrev Outcome (G : Finset (Fin n)) (N : ℕ) := Option (Fin N → ↥G)

def readRows (G : Finset (Fin n)) : Outcome G N → Finset (Fin n)
  | none => if G.card ≤ N then G else ∅
  | some w => univ.image (fun i => (w i).val)

noncomputable def weight (G : Finset (Fin n)) : Outcome G N → ℝ
  | none => if G.card ≤ N then 1 else 0
  | some w => if G.card ≤ N then 0 else drawWeight (uniformWeight G) w

theorem readRows_card (G : Finset (Fin n)) (o : Outcome G N) :
    (readRows G o).card ≤ N := by
  cases o with
  | none =>
    by_cases h : G.card ≤ N <;> simp [readRows, h]
  | some w => simpa [readRows] using (card_image_le
      (s := (univ : Finset (Fin N))) (f := fun i => (w i).val))

theorem readRows_subset (G : Finset (Fin n)) (o : Outcome G N) : readRows G o ⊆ G := by
  cases o with
  | none => by_cases h : G.card ≤ N <;> simp [readRows, h]
  | some w =>
    intro i hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    exact (w t).property

theorem readRows_min (G : Finset (Fin n)) (o : Outcome G N) :
    (readRows G o).card ≤ min G.card N :=
  le_min (card_le_card (readRows_subset G o)) (readRows_card G o)

theorem weight_nonneg (G : Finset (Fin n)) (o : Outcome G N) : 0 ≤ weight G o := by
  cases o with
  | none => simp [weight]; split <;> norm_num
  | some w =>
    by_cases h : G.card ≤ N
    · simp [weight, h]
    · simp only [weight, if_neg h]
      exact Finset.prod_nonneg (fun _ _ => by unfold uniformWeight; positivity)

theorem weight_total (G : Finset (Fin n)) (N : ℕ) : ∑ o : Outcome G N, weight G o = 1 := by
  rw [Fintype.sum_option]
  by_cases h : G.card ≤ N
  · simp [weight, h]
  · have hG := Finset.card_pos.mp (show 0 < G.card by omega)
    let _ : Nonempty (↥G) := ⟨⟨hG.choose, hG.choose_spec⟩⟩
    simp [weight, h, drawWeight_total _ uniform_total]

theorem covers_full (A : Fin n → Fin n → ℝ) (G : Finset (Fin n))
    {v δ η : ℝ} (hd : 0 ≤ δ) (hη : 0 ≤ η) : Covers A G G v δ η := by
  intro y _ _ hf
  have he : G.filter (fun i => v + 3*δ < ∑ j, y j * A i j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hiG, hhigh⟩ := mem_filter.mp hi
    linarith [hf i hiG]
  rw [he]
  simp [mul_nonneg hη (Nat.cast_nonneg G.card)]

theorem cover_of_not_bad (A : Fin n → Fin n → ℝ) (G : Finset (Fin n))
    (v δ η : ℝ) (w : Fin N → ↥G)
    (hw : w ∉ badRows (fun i : ↥G => A i.val) v δ η N) :
    Covers A G (readRows G (some w)) v δ η := by
  classical
  intro y hy ht hf
  let P (i : Fin n) := v + 3*δ < ∑ j, y j * A i j
  have card : (univ.filter (fun i : ↥G => P i.val)).card = (G.filter P).card := by
    simpa only [attach_eq_univ, card_map, card_univ, Fintype.card_coe] using
      congrArg Finset.card (Finset.filter_attach P G)
  by_contra! h
  apply hw
  apply mem_filter.mpr
  refine ⟨mem_univ _, y, hy, ht, fun t => hf _ (mem_image.mpr ⟨t, mem_univ _, rfl⟩), ?_⟩
  change η * Fintype.card ↥G < ((univ.filter (fun i : ↥G => P i.val)).card : ℝ)
  simpa only [card, Fintype.card_coe] using h

/-- Uniform failure over all feasible strategies, including candidates
chosen after all group samples and all subsequent column answers are known.
The budget here is the globally scheduled integer draw count. -/
theorem group_failure [NeZero n] (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc 0 1)
    (G : Finset (Fin n)) (v : ℝ) {δ η ξ : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ)
    {N : ℕ} (hN : N = rowDraws n (netSize n δ) η ξ) :
    ∑ o ∈ univ.filter (fun o : Outcome G N => ¬ Covers A G (readRows G o) v δ η),
      weight G o ≤ ξ := by
  classical
  rw [sum_filter, Fintype.sum_option]
  by_cases h : G.card ≤ N
  · simpa [readRows, weight, h, covers_full A G hδ.le hη.le] using hξ.le
  · have hG := Finset.card_pos.mp (show 0 < G.card by omega)
    let _ : Nonempty (↥G) := ⟨⟨hG.choose, hG.choose_spec⟩⟩
    have hm : Fintype.card ↥G ≤ n := by simpa using (Finset.card_le_univ G)
    have mass := Paper01.DrawApplications.row_cohort hm (fun i : ↥G => A i.val)
      (fun i j => hA i.val j) v hδ hη hξ
    change ∑ w ∈ badRows (fun i : ↥G => A i.val) v δ η
      (rowDraws n (netSize n δ) η ξ), drawWeight (uniformWeight ↥G) w ≤ ξ at mass
    rw [← hN] at mass
    simp only [weight, if_neg h, ite_self, zero_add]
    rw [← sum_filter]
    apply le_trans _ mass
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      by_contra hbad
      exact (mem_filter.mp hw).2 (cover_of_not_bad A G v δ η w hbad)
    · intro w _ _
      exact Finset.prod_nonneg (fun _ _ => by unfold uniformWeight; positivity)

#print axioms group_failure
#print axioms weight_total
#print axioms readRows_card

end Paper01.Upper.GroupedRowDraw
