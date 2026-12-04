import SparseSchedule
import SparseAlgorithm

/-! The output, including its tie breaking in both branches, is a function
of data revealed by the sparse threshold procedure's finite query schedule. -/

namespace Paper01.Upper.SparsePayoff
open Finset
open scoped Classical

theorem mixOutput_prefix {n T : ℕ} (U τ : ℝ) {y z : ℕ → Fin n → ℝ}
    (eq : ∀ r < T, y r = z r) : mixOutput T U τ y = mixOutput T U τ z := by
  classical
  have massEq (r : Fin T) : mass τ y r = mass τ z r := by
    have avail : available τ y r = available τ z r := by
      ext j
      simp only [mem_available]
      constructor
      · intro h i hi
        rw [← eq i (hi.trans r.isLt)]
        exact h i hi
      · intro h i hi
        rw [eq i (hi.trans r.isLt)]
        exact h i hi
    simp only [mass, heavy, avail, eq r r.isLt]
  let combine (a : Fin T → ℝ) (ys : Fin T → Fin n → ℝ) : Fin n → ℝ :=
    if hz : ∃ r : Fin T, a r = 0 then ys (Classical.choose hz)
    else InverseMix.mixture (fun r => (1/(U*a r))/(∑ k, 1/(U*a k))) ys
  change combine (fun r => mass τ y r) (fun r => y r) =
      combine (fun r => mass τ z r) (fun r => z r)
  rw [funext massEq, funext (fun (r : Fin T) => eq r r.isLt)]

end Paper01.Upper.SparsePayoff

namespace Paper01.Upper.SparseRun
open Finset
open scoped Classical
variable {m n : ℕ}

theorem test_eq_of_prior [Nonempty (Fin n)] {p q : Problem m n}
    (hk : p.known = q.known) (S : Finset (Fin m)) (T : ℕ)
    (hpq : PriorAgreement p q (2*T+1)) : test p S T = test q S T := by
  classical
  have pr (r : ℕ) (hr : r < T) : PriorAgreement p q (2*r+1) :=
    prior_mono hpq (by omega)
  have emptyEq (r : ℕ) (hr : r < T) :
      (p.K (p.run r)).Nonempty ↔ (q.K (q.run r)).Nonempty := by
    rw [restricted_game_eq_of_prior hk r (pr r hr)]
  have candidates : ∀ r < T, p.y r = q.y r :=
    fun r hr => candidate_eq_of_prior hk r (pr r hr)
  have pred (r : ℕ) :
      (r < T ∧ ¬ (p.K (p.run r)).Nonempty) ↔ (r < T ∧ ¬ (q.K (q.run r)).Nonempty) :=
    ⟨fun h => ⟨h.1, fun hq => h.2 ((emptyEq r h.1).mpr hq)⟩,
     fun h => ⟨h.1, fun ph => h.2 ((emptyEq r h.1).mp ph)⟩⟩
  have hex := exists_congr pred
  have vEq : p.v = q.v := congrArg Known.v hk
  have τEq : p.τ = q.τ := congrArg Known.τ hk
  have VEq : p.V = q.V := by
    have ct : p.cutoff = q.cutoff := congrArg Known.cutoff hk
    have c : p.c = q.c := congrArg Known.c hk
    funext j
    simp only [Problem.V, ct, c]
  by_cases hp : ∃ r, r < T ∧ ¬ (p.K (p.run r)).Nonempty
  · have hq := hex.mp hp
    have ef : Nat.find hp = Nat.find hq := Nat.le_antisymm
      (Nat.find_min' hp ((pred _).mpr (Nat.find_spec hq)))
      (Nat.find_min' hq ((pred _).mp (Nat.find_spec hp)))
    obtain ⟨stateEq, rowEq⟩ := known_state_of_prior hk (Nat.find hp)
      (pr _ (Nat.find_spec hp).1)
    have rowsEq := congrArg State.rows stateEq
    have chosen := SparseDual.rowPick_local p.A q.A p.V (p.run (Nat.find hp)).rows p.v S rowEq
    simp only [test, dif_pos hp, dif_pos hq, Sum.inl.injEq]
    rw [chosen, VEq, vEq, rowsEq, ef]
  · have hq := fun hq => hp (hex.mpr hq)
    simp only [test, dif_neg hp, dif_neg hq, Sum.inr.injEq, τEq]
    exact SparsePayoff.mixOutput_prefix 2 q.τ candidates

#print axioms test_eq_of_prior

end Paper01.Upper.SparseRun
