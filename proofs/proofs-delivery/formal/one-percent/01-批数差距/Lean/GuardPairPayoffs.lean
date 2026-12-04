import GuardNoisePayoffs

/-! Strong payoff certificate for the two-set terminal construction. All
columns in U dominate the terminal column, and only columns outside U
need a marked-row cover and the sparse density estimate. -/

namespace Paper01.GuardPairPayoffs

open Finset Paper01.Upper IntervalSolver GuardNoisePayoffs

noncomputable section

variable {n r : ℕ} [NeZero n]

theorem counted_pair (A : Fin n → Fin n → ℚ) (binary : NearModel.Binary A)
    (term : Fin n) (U G : Finset (Fin n)) (hG : G.Nonempty)
    (anchor : Fin n) (hanchor : anchor ∉ U) (mark : Fin r → Fin n)
    (cover : ∀ j, j ∉ U → ∃ a, A (mark a) j = 1)
    (terminal : ∀ i, A i term = if i ∈ G then 1 else 0)
    (block : ∀ j ∈ U, ∀ i ∈ G, A i j = 1) {p : ℝ} (hp : p ≤ 1)
    (counts : ∀ j, j ∉ U → (p/2) * G.card ≤ ((G.filter (fun i => A i j = 1)).card:ℝ)) :
    level r p ≤ gameValue (fun i j => (A i j:ℝ)) ∧
      ∀ (s : ℝ) (x y : HiddenPath.Search.Mixed (Fin n)), NearModel.Good A s .gap (x,y) →
        level r p - s ≤ ∑ i ∈ G, x.weight i := by
  let f (j : Fin n) := if j = term ∨ j ∉ U then j else anchor
  let C (i j : Fin n) := A i (f j)
  have fterm : f term = term := by simp [f]
  have foutside (j : Fin n) (h : j ≠ term) : f j ∉ U := by
    by_cases hj : j ∈ U <;> simp [f,h,hj,hanchor]
  have cc : ∀ j, j ≠ term → ∃ a, C (mark a) j = 1 :=
    fun j h => cover (f j) (foutside j h)
  have ccount : ∀ j, j ≠ term → (p/2)*G.card ≤ ((G.filter (fun i => C i j = 1)).card:ℝ) :=
    fun j h => counts (f j) (foutside j h)
  have ct (i : Fin n) : C i term = if i ∈ G then 1 else 0 := by simp [C,fterm,terminal]
  have vC := (counted_binary C (fun i j => binary i (f j)) term G hG mark cc ct hp ccount).1
  let AR (i j : Fin n) := (A i j:ℝ)
  let CR (i j : Fin n) := (C i j:ℝ)
  have unit (i j : Fin n) : AR i j ∈ Set.Icc (0:ℝ) 1 := by
    rcases binary i j with h|h <;> simp [AR,h]
  have dom (j : Fin n) (hj : j ∈ U) (i : Fin n) : AR i term ≤ AR i j := by
    by_cases gi : i ∈ G
    · simp [AR,terminal,gi,block j hj i gi]
    · simpa [AR,terminal,gi] using (unit i j).1
  have transfer (s : ℝ) (x : Mix (Fin n)) (hx : lower CR x s) : lower AR x s := by
    intro j
    by_cases h : j ∈ U
    · have ht : s ≤ mean x (fun i => AR i term) := by simpa only [CR,C,fterm,AR] using hx term
      exact ht.trans (mean_mono x (dom j h))
    · simpa [CR,C,AR,f,h] using hx j
  have vcomp : gameValue CR ≤ gameValue AR := by
    apply csSup_le_csSup
    · refine ⟨1,?_⟩
      rintro s ⟨x,hx⟩
      have h1 : mean x (fun i => AR i term) ≤ 1 := by simpa using mean_mono x (fun i => (unit i term).2)
      exact (hx term).trans h1
    · let x := OutputMatch.upperModelStrategy (HiddenPath.Search.lift (HiddenPath.point (0:Fin n)))
      refine ⟨0,x,?_⟩
      intro j
      simpa [CR,C,AR] using mean_mono x (fun i => (unit i (f j)).1)
    · rintro s ⟨x,hx⟩
      exact ⟨x,transfer s x hx⟩
  have v := vC.trans vcomp
  refine ⟨v,?_⟩
  intro s x y hg
  have termReal (i : Fin n) : (A i term:ℝ) = if i ∈ G then 1 else 0 := by
    by_cases gi : i ∈ G <;> simp [terminal,gi]
  exact (sub_le_sub_right v s).trans (gap_forces_mass _ term G termReal
    (OutputMatch.upperModelStrategy x) (OutputMatch.upperModelStrategy y) hg)

#print axioms counted_pair

end
end Paper01.GuardPairPayoffs
