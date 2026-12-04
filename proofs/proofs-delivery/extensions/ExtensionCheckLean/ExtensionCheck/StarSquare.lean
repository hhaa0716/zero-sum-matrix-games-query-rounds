import ExtensionCheck.StarOracle

/-! Statement on the adjacency table alone; the centre map used in the
correctness proof is recovered by unique choice from its degree promise. -/
namespace Paper01.StarForest
open Finset

abbrev Square (n : ℕ) := Board (Fin (n+1)) (Fin (n+1))

def live {n : ℕ} (G : Square n) : Finset (Fin (n+1)) :=
  univ.filter fun r => ∃ c, G r c = true

def HasMaximumSize {n : ℕ} (G : Square n) (m : ℕ) : Prop :=
  ∃ (S : Finset (Fin (n+1))) (mate : Fin (n+1) → Fin (n+1)),
    Maximum G S mate ∧ S.card = m

theorem owner_of_degree_one {n : ℕ} (G : Square n)
    (degrees : ∀ c, (univ.filter fun r => G r c = true).card = 1) :
    ∃ owner : Fin (n+1) → Fin (n+1), Represents G owner ∧ active owner = live G := by
  choose owner h using fun c => card_eq_one.mp (degrees c)
  have hg : Represents G owner := by
    intro r c
    have hmem : r ∈ univ.filter (fun i => G i c = true) ↔ r ∈ ({owner c} : Finset (Fin (n+1))) := by rw [h c]
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hmem
    exact hmem.trans eq_comm
  refine ⟨owner, hg, ?_⟩
  ext r
  simp only [active, mem_image, mem_univ, true_and, live, mem_filter]
  exact exists_congr (fun c => (hg r c).symm)

theorem all_have_mates {n : ℕ} {G : Square n} {owner : Fin (n+1) → Fin (n+1)}
    (hg : Represents G owner) : HasMaximumSize G (active owner).card := by
  classical
  have hex : ∀ r ∈ active owner, ∃ c, owner c = r := by
    intro r hr
    obtain ⟨c, _, hc⟩ := mem_image.mp hr
    exact ⟨c, hc⟩
  let f (r : Fin (n+1)) := if hr : r ∈ active owner then (hex r hr).choose else 0
  refine ⟨active owner, f, maximum_of_all hg ?_ rfl, rfl⟩
  intro r hr
  simpa [f, hr] using (hex r hr).choose_spec

/-- There are N=n+1 vertices on each side. Both algorithms depend on n and k
alone; the graph appears only after the quantification over rules. -/
theorem adjacency_upper (n k : ℕ) (hk : 2 ≤ k) :
    ∃ (size : LineTree (Fin (n+1)) (Fin (n+1)) ℕ)
      (witness : LineTree (Fin (n+1)) (Fin (n+1))
        (Finset (Fin (n+1)) × (Fin (n+1) → Fin (n+1)))),
    (∀ G : Square n,
      (∀ c, (univ.filter fun r => G r c = true).card = 1) → (live G).card ≤ k →
      HasMaximumSize G (LineTree.eval G size) ∧
      let out := LineTree.eval G witness
      Maximum G out.1 out.2) ∧
    ∀ G : Square n,
      LineTree.batches G size ≤ 2*k-2 ∧ LineTree.batches G witness ≤ 2*k-1 ∧
      LineTree.queries G size ≤ (2*k-2)*(n+1) ∧
      LineTree.queries G witness ≤ (2*k-1)*(n+1) := by
  refine ⟨sizeRule k, witnessRule k, ?_, ?_⟩
  · intro G hd hc
    obtain ⟨owner, hg, he⟩ := owner_of_degree_one G hd
    have hh := (fixed_centres_upper k (by omega)).1 G owner hg (he ▸ hc)
    exact ⟨hh.1 ▸ all_have_mates hg, hh.2⟩
  · intro G
    have h := (fixed_centres_upper k (by omega)).2 G
    have a : 2*(k-1) = 2*k-2 := by omega
    have b : 2*k-2+1 = 2*k-1 := by omega
    simpa only [Fintype.card_fin, max_self, b, a] using h

#print axioms adjacency_upper
end Paper01.StarForest


