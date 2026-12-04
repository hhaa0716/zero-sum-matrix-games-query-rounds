import SparseLocality

/-! Ordered entry-query batches for one sparse threshold decision. The
entire chosen-batch schedule is causal, including row discovery after
the preceding column batch has returned. -/

namespace Paper01.Upper.SparseRun
open Finset
open scoped Classical
variable {m n : ℕ}

noncomputable def rowCells (R : Finset (Fin m)) (n : ℕ) : List (Fin m × Fin n) :=
  (R ×ˢ (univ : Finset (Fin n))).toList

noncomputable def colCells (m : ℕ) (Q : Finset (Fin n)) : List (Fin m × Fin n) :=
  ((univ : Finset (Fin m)) ×ˢ Q).toList

@[simp] theorem mem_rowCells {R : Finset (Fin m)} {i : Fin m} {j : Fin n} :
    (i,j) ∈ rowCells R n ↔ i ∈ R := by simp [rowCells]

@[simp] theorem mem_colCells {Q : Finset (Fin n)} {i : Fin m} {j : Fin n} :
    (i,j) ∈ colCells m Q ↔ j ∈ Q := by simp [colCells]

noncomputable def Problem.schedule (p : Problem m n) : ℕ → List (Fin m × Fin n)
  | 0 => rowCells (p.run 0).rows n
  | u+1 => if u%2=0 then colCells m (p.batch (p.run (u/2)))
           else rowCells (p.neighbors (p.batch (p.run (u/2)))) n

@[simp] theorem Problem.schedule_initial (p : Problem m n) :
    p.schedule 0 = rowCells (p.run 0).rows n := rfl

@[simp] theorem Problem.schedule_cols (p : Problem m n) (r : ℕ) :
    p.schedule (2*r+1) = colCells m (p.batch (p.run r)) := by
  change (if 2*r%2=0 then _ else _) = _
  rw [if_pos (by omega), show 2*r/2 = r by omega]

@[simp] theorem Problem.schedule_rows (p : Problem m n) (r : ℕ) :
    p.schedule (2*r+2) = rowCells (p.neighbors (p.batch (p.run r))) n := by
  change (if (2*r+1)%2=0 then _ else _) = _
  rw [if_neg (by omega), show (2*r+1)/2 = r by omega]

def Problem.entry (p : Problem m n) (ij : Fin m × Fin n) : ℝ := p.aug (some ij.1) ij.2

/-- Two boards return the same entries on all batches asked by the first
board strictly before t. No agreement is required on any other cell. -/
def PriorAgreement (p q : Problem m n) (t : ℕ) : Prop :=
  ∀ u < t, ∀ ij ∈ p.schedule u, p.entry ij = q.entry ij

theorem prior_mono {p q : Problem m n} {s t : ℕ}
    (h : PriorAgreement p q t) (hst : s ≤ t) : PriorAgreement p q s :=
  fun u hu => h u (hu.trans_le hst)

def EqualRows (p q : Problem m n) (R : Finset (Fin m)) : Prop :=
  ∀ i ∈ R, ∀ j, p.entry (i,j) = q.entry (i,j)

private theorem equalRunZero {p q : Problem m n} (hknown : p.known = q.known) :
    p.run 0 = q.run 0 := by
  have hb := congrArg Known.b hknown
  have hc := congrArg Known.cutoff hknown
  change p.b = q.b at hb
  change p.cutoff = q.cutoff at hc
  simp only [Problem.run, hc, hb]

theorem rowAnswers_eq {p q : Problem m n} {R : Finset (Fin m)} (h : EqualRows p q R) :
    p.rowAnswers R = q.rowAnswers R := by
  funext i hi j
  exact h i hi j

theorem K_eq_known_rows {p q : Problem m n} {s : State m n} (hk : p.known = q.known)
    (hr : EqualRows p q s.rows) : p.K s = q.K s := by
  rw [← p.fill_K s, ← q.fill_K s, hk, rowAnswers_eq hr]

theorem choice_eq_known_rows {p q : Problem m n} {s : State m n} (hk : p.known = q.known)
    (hr : EqualRows p q s.rows) : p.choice s = q.choice s := by
  rw [← p.fill_choice s, ← q.fill_choice s, hk, rowAnswers_eq hr]

theorem batch_eq_known_rows {p q : Problem m n} {s : State m n} (hk : p.known = q.known)
    (hr : EqualRows p q s.rows) : p.batch s = q.batch s := by
  rw [← p.askCols_is_batch s, ← q.askCols_is_batch s, hk, rowAnswers_eq hr]

private theorem neighbors_eq_known_cols {p q : Problem m n} {Q : Finset (Fin n)}
    (hk : p.known = q.known) (hcol : ∀ j ∈ Q, ∀ i, p.entry (i,j) = q.entry (i,j)) :
    p.neighbors Q = q.neighbors Q := by
  have he : p.colAnswers Q = q.colAnswers Q := by
    funext j hj i
    exact hcol j hj i
  rw [← p.askRows_is_neighbors Q, ← q.askRows_is_neighbors Q, hk, he]

private theorem neighbors_at_eq {p q : Problem m n} {r : ℕ} (hk : p.known = q.known)
    (hpq : PriorAgreement p q (2*r+2)) (he : p.run r = q.run r)
    (hr : EqualRows p q (p.run r).rows) :
    p.neighbors (p.batch (p.run r)) = q.neighbors (q.batch (q.run r)) := by
  have hb := batch_eq_known_rows (s := p.run r) hk hr
  have hn := neighbors_eq_known_cols (Q := p.batch (p.run r)) hk (fun j hj i =>
    hpq (2*r+1) (by omega) (i,j) (by simpa only [Problem.schedule_cols, mem_colCells] using hj))
  exact hn.trans (congrArg q.neighbors (hb.trans (congrArg q.batch he)))

/-- All state components and every row needed by the next LP are determined
by actual earlier batch responses. The base includes the queried high rows. -/
theorem known_state_of_prior {p q : Problem m n} (hk : p.known = q.known) (r : ℕ)
    (hpq : PriorAgreement p q (2*r+1)) :
    p.run r = q.run r ∧ EqualRows p q (p.run r).rows := by
  induction r with
  | zero =>
    refine ⟨equalRunZero hk, fun i hi j => hpq 0 (by omega) (i,j) ?_⟩
    simpa only [Problem.schedule_initial, mem_rowCells] using hi
  | succ r ih =>
    obtain ⟨he, hr⟩ := ih (prior_mono hpq (by omega))
    have hb := (batch_eq_known_rows (s := p.run r) hk hr).trans (congrArg q.batch he)
    have hn := neighbors_at_eq hk (prior_mono hpq (by omega)) he hr
    refine ⟨?_, ?_⟩
    · change (⟨(p.run r).rows ∪ _, (p.run r).cols \ _⟩ : State m n) = ⟨_, _⟩
      rw [hn, hb, he]
    · intro i hi j
      rcases mem_union.mp hi with hi | hi
      · exact hr i hi j
      · exact hpq (2*r+2) (by omega) (i,j) (by simpa only [Problem.schedule_rows, mem_rowCells] using hi)

/-- Causality of the entire selected entry list (including its order). -/
theorem schedule_eq_of_prior {p q : Problem m n} (hk : p.known = q.known) (u : ℕ)
    (hpq : PriorAgreement p q u) : p.schedule u = q.schedule u := by
  cases u with
  | zero => rw [Problem.schedule_initial, Problem.schedule_initial, equalRunZero hk]
  | succ t =>
    let r := t/2
    by_cases h : t%2=0
    · have et : t+1 = 2*r+1 := by dsimp [r]; omega
      rw [et] at hpq ⊢
      obtain ⟨he, hr⟩ := known_state_of_prior hk r hpq
      rw [Problem.schedule_cols, Problem.schedule_cols, batch_eq_known_rows (s := p.run r) hk hr, he]
    · have et : t+1 = 2*r+2 := by dsimp [r]; omega
      rw [et] at hpq ⊢
      obtain ⟨he, hr⟩ := known_state_of_prior hk r (prior_mono hpq (by omega))
      rw [Problem.schedule_rows, Problem.schedule_rows, neighbors_at_eq hk hpq he hr]

theorem candidate_eq_of_prior {p q : Problem m n} (hk : p.known = q.known) (r : ℕ)
    (hpq : PriorAgreement p q (2*r+1)) : p.y r = q.y r := by
  obtain ⟨he, hr⟩ := known_state_of_prior hk r hpq
  exact (choice_eq_known_rows (s := p.run r) hk hr).trans (congrArg q.choice he)

theorem restricted_game_eq_of_prior {p q : Problem m n} (hk : p.known = q.known) (r : ℕ)
    (hpq : PriorAgreement p q (2*r+1)) : p.K (p.run r) = q.K (q.run r) := by
  obtain ⟨he, hr⟩ := known_state_of_prior hk r hpq
  exact (K_eq_known_rows (s := p.run r) hk hr).trans (congrArg q.K he)

#print axioms schedule_eq_of_prior
#print axioms candidate_eq_of_prior
#print axioms restricted_game_eq_of_prior
end Paper01.Upper.SparseRun
