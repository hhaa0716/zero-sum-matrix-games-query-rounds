import PairBase

/-! The marked shells leave a whole final prefix unplanted. The strip
simulator can therefore reveal one more column prefix than it could for
the original single-terminal strong board. All batch indices start at 0. -/
namespace Paper01.PairShell

open NearSimulation

variable {n r k : ℕ} {t : ℕ → ℕ}

def real (r k : ℕ) (t : ℕ → ℕ) (w : World n) (q : Cell n) : ℚ :=
  if (w.2.symm q.2).val < k then
    NearBoards.board r (GuardReplay.sizes k t) w.1 w.2 false q.1 q.2
  else 1

abbrev Nested (r k : ℕ) (t : ℕ → ℕ) :=
  ∀ a b : ℕ, a ≤ b → b ≤ r → GuardReplay.sizes k t b ≤ GuardReplay.sizes k t a

private def active (r : ℕ) (sizes : ℕ → ℕ) (w : World n) (u : ℕ) (q : Cell n) : Prop :=
  let i := (w.1.symm q.1).val
  let j := (w.2.symm q.2).val
  i < r ∧ 2*i ≤ u ∧ j < sizes i ∧ (u = 2*i ∨ sizes (i+1) ≤ j)

private theorem transfer (sizes : ℕ → ℕ) (anti : ∀ a b, a ≤ b → b ≤ r → sizes b ≤ sizes a)
    (w w' : World n) {u v : ℕ} (huv : u < v) (hv : v ≤ 2*r)
    (h : prefixKey sizes v w = prefixKey sizes v w') (q : Cell n) :
    active r sizes w u q → active r sizes w' u q := by
  obtain ⟨row,col⟩ := (prefixKey_eq sizes v w w').mp h
  dsimp only [active]
  rintro ⟨hir, used, inside, phase⟩
  have eq := inverse_eq w.1 w'.1 (fun h => h.val < (v+1)/2) row q.1 (by omega)
  rw [←eq]
  have depth : v/2 ≤ r := by omega
  have before : (w.1.symm q.1).val ≤ v/2 := by omega
  have upper := inverse_lt_iff w.2 w'.2 col q.2 (anti _ _ before depth)
  refine ⟨hir,used,upper.mp inside,?_⟩
  rcases phase with fresh | done
  · exact Or.inl fresh
  · by_cases fresh : u = 2*(w.1.symm q.1).val
    · exact Or.inl fresh
    · have completed : (w.1.symm q.1).val+1 ≤ v/2 := by omega
      have eq' := inverse_lt_iff w.2 w'.2 col q.2 (anti _ _ completed depth)
      exact Or.inr (le_of_not_gt (fun low => (not_lt_of_ge done) (eq'.mpr low)))

/-- Every earlier reply is fixed by the current prefix, including the
prefix after the final strip has been sealed and U revealed. -/
theorem prefix_answer (anti : Nested r k t) (w w' : World n) {u v : ℕ}
    (huv : u < v) (hv : v ≤ 2*r+1)
    (h : GuardReplay.key k t v w = GuardReplay.key k t v w') (q : Cell n) :
    GuardReplay.sim r k t w u q = GuardReplay.sim r k t w' u q := by
  cases v with
  | zero => omega
  | succ v =>
    have eq : prefixKey (GuardReplay.sizes k t) v w = prefixKey (GuardReplay.sizes k t) v w' := h
    have col := ((prefixKey_eq (GuardReplay.sizes k t) v w w').mp eq).2
    have cut : GuardReplay.sizes k t (v/2) ≤ k := anti 0 (v/2) (by omega) (by omega)
    have outside := inverse_lt_iff w.2 w'.2 col q.2 cut
    by_cases inner : (w.2.symm q.2).val < k
    · simp only [GuardReplay.sim,inner,outside.mp inner,if_true]
      cases u with
      | zero => rfl
      | succ u =>
        have same := propext (Iff.intro
          (transfer _ anti w w' (u:=u) (by omega) (by omega) eq q)
          (transfer _ anti w' w (u:=u) (by omega) (by omega) eq.symm q))
        exact ite_cond_congr same
    · have inner' : ¬ (w'.2.symm q.2).val < k := fun h' => inner (outside.mpr h')
      simp only [GuardReplay.sim,if_neg inner,if_neg inner']

/-- After batch 2r, even the final planted strip has been corrected. -/
theorem last_region (hr : 0 < r) (w : World n) (q : Cell n) :
    ¬ GuardReplay.region r k t w (2*r) q := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show 2*(l+1) = (2*l+1)+1 by omega]
  change ¬ ((2*l+1+1)/2 ≤ (w.1.symm q.1).val ∧ (w.1.symm q.1).val < l+1 ∧ _)
  omega

/-- Outside the collision region the simulated answer equals the no-noise,
no-F rectangle shell oracle, without any singleton-terminal assumption. -/
theorem real_answer (anti : Nested r k t) (w : World n) (m : ℕ) (q : Cell n)
    (safe : ¬ GuardReplay.region r k t w m q) :
    GuardReplay.sim r k t w m q = real r k t w q := by
  by_cases hj : (w.2.symm q.2).val < k
  · simp only [GuardReplay.sim,real,hj,if_true,NearBoards.board_eq,Bool.false_eq_true,
      false_and,or_false]
    cases m with
    | zero =>
      have neg : ¬ (w.1.symm q.1).val < r := fun hi => safe ⟨hi,hj⟩
      simp [neg]
    | succ m =>
      let i := (w.1.symm q.1).val
      let j := (w.2.symm q.2).val
      let sz := GuardReplay.sizes k t
      change ¬ ((m+1)/2 ≤ i ∧ i < r ∧ j < sz (m/2+1)) at safe
      change (if i < r ∧ 2*i ≤ m ∧ j < sz i ∧ (m = 2*i ∨ sz (i+1) ≤ j) then 1 else 0) =
        (if i < r ∧ sz (i+1) ≤ j ∧ j < sz i then (1:ℚ) else 0)
      congr 1
      apply propext
      constructor
      · rintro ⟨hr,_,low,step | done⟩
        · refine ⟨hr,?_,low⟩
          by_contra! h
          have eq : m/2+1 = i+1 := by omega
          exact safe ⟨by omega,hr,eq.symm ▸ h⟩
        · exact ⟨hr,done,low⟩
      · rintro ⟨hr,high,low⟩
        refine ⟨hr,?_,low,Or.inr high⟩
        by_contra! h
        exact safe ⟨by omega,hr,low.trans_le (anti (m/2+1) i (by omega) hr.le)⟩
  · simp [GuardReplay.sim,real,hj]

#print axioms prefix_answer
#print axioms last_region
#print axioms real_answer

theorem sizes_self (t : ℕ → ℕ) : GuardReplay.sizes (t 0) t = t := by
  funext a
  cases a <;> rfl

theorem shell_answer (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (w : PairBase.Labels n) (m : ℕ) (q : Cell n)
    (safe : ¬ GuardReplay.region r (t 0) t w.1 m q) :
    GuardReplay.sim r (t 0) t w.1 m q = PairBase.shell r t w q := by
  apply (real_answer (k:=t 0) (t:=t) (by simpa only [Nested,sizes_self] using anti) w.1 m q safe).trans
  simp only [real,PairBase.shell,sizes_self]

theorem shell_terminal [NeZero n] (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (hpos : 0 < t r) (w : PairBase.Labels n) (i : Fin n) :
    PairBase.shell r t w (i,PairBase.term w) = 0 := by
  have h0 : 0 < t 0 := hpos.trans_le (anti _ _ (Nat.zero_le _) le_rfl)
  simp [PairBase.shell,PairBase.term,NearBoards.board_eq,h0]
  intro hr hz
  have h := hpos.trans_le (anti ((w.1.1.symm i).val+1) r (by omega) le_rfl)
  omega

#print axioms shell_answer
#print axioms shell_terminal

end Paper01.PairShell
