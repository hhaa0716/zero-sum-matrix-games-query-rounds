import G4Sign

/-! One sample from each pure action against the current opposing mixture.
The program is a function of the public history alone. In particular, it
does not know M, the target s or the conditional probabilities of signals. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Paper01.Upper.IntervalSolver Complexity Batch2 Finset
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

namespace Block
def prepend (p : Actions n) (k : ℝ → Strategy n) : Strategy n :=
  fun h => match h.getLast? with
    | none => p
    | some a => k a.2 h.dropLast

omit [NeZero n] in
theorem suffix (p : Actions n) (k : ℝ → Strategy n) (a : Cell n × ℝ) (h : Past n) :
    prepend p k (h ++ [a]) = k a.2 h := by
  simp [prepend,List.getLast?_append]

theorem continuation (p : Actions n) (k : ℝ → Strategy n) (M : Loss n)
    (s : ℝ) (a : Cell n × ℝ) (b : ℕ) (h : Past n) :
    scoreSign (prepend p k) M s b (h ++ [a]) = scoreSign (k a.2) M s b h := by
  induction b generalizing h with
  | zero => simp only [scoreSign,suffix]
  | succ b ih =>
    rw [scoreSign,suffix,scoreSign]
    apply congrArg (E _)
    funext c
    rw [←List.cons_append, ←List.cons_append, ih, ih]

def signMass (m : ℝ) (z : Bool) : ℝ := if z then (1+m)/2 else (1-m)/2

def signal (z : Bool) : ℝ := if z then 1 else -1

def weight (M : Loss n) (p : Actions n) :=
  Lot.joint (move p) (fun c => signMass (M c.1 c.2))

omit [NeZero n] in
theorem weight_prob (M : Loss n) (hm : ∀ i j, |M i j| ≤ 1) (p : Actions n) :
    Prob (weight M p) := by
  apply Lot.joint_prob (move_ok p)
  intro c
  have h := abs_le.mp (hm c.1 c.2)
  constructor
  · intro z
    unfold signMass
    split <;> linarith
  · rw [Fintype.sum_bool]
    simp [signMass]
    ring

omit [NeZero n] in
theorem weight_mean (M : Loss n) (p : Actions n) :
    E (weight M p) (fun a => signal a.2) = E (move p) (fun c => M c.1 c.2) := by
  unfold weight
  rw [Lot.split]
  apply congrArg (E _)
  funext c
  rw [E,Fintype.sum_bool]
  simp [signal,signMass]
  ring

theorem play_one (M : Loss n) (p : Actions n) (k : ℝ → Strategy n) (s : ℝ) (b : ℕ) :
    scoreSign (prepend p k) M s (b+1) [] =
    E (weight M p) (fun a => scoreSign (k (signal a.2)) M s b []) := by
  rw [scoreSign,weight,Lot.split]
  change E (move p) _ = _
  apply congrArg (E _)
  funext c
  rw [E,Fintype.sum_bool]
  have r (x : ℝ) : scoreSign (prepend p k) M s b [(c,x)] =
      scoreSign (k x) M s b [] := continuation p k M s (c,x) b []
  simp [r,signal,signMass]

variable {I : Type} [DecidableEq I]

def collect (w : I → Actions n) : List I → ((I → ℝ) → Strategy n) → Strategy n
  | [], k => k (fun _ => 0)
  | i :: l, k => prepend (w i) fun r => collect w l (fun v => k (Function.update v i r))

theorem collect_ok (w : I → Actions n) (l : List I) (M : Loss n)
    (hm : ∀ i j, |M i j| ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ) (z : Ω → I → ℝ), Prob P ∧
      (∀ a i, |z a i| ≤ 1) ∧
      (∀ i ∈ l, E P (fun a => z a i) = E (move (w i)) (fun c => M c.1 c.2)) ∧
      ∀ k b s, scoreSign (collect w l k) M s (l.length + b) [] =
        E P (fun a => scoreSign (k (z a)) M s b []) := by
  induction l with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => 0,⟨fun _ => zero_le_one,by simp⟩,
      by simp,by simp,?_⟩
    intro k b s
    simp [collect,E]
  | cons i l ih =>
    obtain ⟨Ω,fi,P,z,ok,hz,mean,run⟩ := ih
    let Q := weight M (w i)
    have qp : Prob Q := weight_prob M hm _
    let U := Lot.joint Q (fun _ => P)
    let Z := fun a : (Cell n × Bool) × Ω => Function.update (z a.2) i (signal a.1.2)
    refine ⟨_,inferInstance,U,Z,Lot.joint_prob qp (fun _ => ok),?_,?_,?_⟩
    · intro a j
      unfold Z
      by_cases h : j = i
      · subst j
        cases e : a.1.2 <;> simp [signal]
      · rw [Function.update_of_ne h]
        exact hz a.2 j
    · intro j hj
      unfold U Z
      rw [Lot.split]
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, E_const ok]
        exact weight_mean M (w i)
      · simp only [Function.update_of_ne h,E_const qp]
        exact mean j ((List.mem_cons.mp hj).resolve_left h)
    · intro k b s
      unfold U Z
      rw [List.length_cons,Nat.succ_add,collect,play_one,Lot.split]
      apply congrArg (E _)
      funext a
      exact run _ b s

end Block

theorem block_run (p : Actions n) (k : (Fin n → ℝ) → (Fin n → ℝ) → Strategy n) (b : ℕ) :
    ∃ π : Strategy n, ∀ M : Loss n, (∀ i j, |M i j| ≤ 1) → ∀ s : ℝ,
      ∃ (ι : Type) (_ : Fintype ι) (P : ι → ℝ) (u v : ι → Fin n → ℝ), Prob P ∧
      (∀ a i, |u a i| ≤ 1) ∧ (∀ a j, |v a j| ≤ 1) ∧
      (∀ i, E P (fun a => u a i) = E p.2.val (M i)) ∧
      (∀ j, E P (fun a => v a j) = E p.1.val (fun i => M i j)) ∧
      scoreSign π M s (2*n+b) [] = E P (fun a => scoreSign (k (u a) (v a)) M s b []) := by
  let w : (Fin n ⊕ Fin n) → Actions n := Sum.elim
    (fun i => (Matched.pureRow i,p.2)) (fun j => (p.1,Matched.pureRow j))
  let l : List (Fin n ⊕ Fin n) := (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr
  let q := fun z : (Fin n ⊕ Fin n) → ℝ => k (fun i => z (.inl i)) (fun j => z (.inr j))
  refine ⟨Block.collect w l q,?_⟩
  intro M hm s
  obtain ⟨Ω,fi,P,z,ok,hz,mean,run⟩ := Block.collect_ok w l M hm
  refine ⟨Ω,fi,P,fun a i => z a (.inl i),fun a j => z a (.inr j),
    ok,fun a i => hz a _,fun a j => hz a _,?_,?_,?_⟩
  · intro i
    rw [mean (.inl i) (by simp [l])]
    simp [w,move,E,Fintype.sum_prod_type,Matched.pureRow]
  · intro j
    rw [mean (.inr j) (by simp [l])]
    simp [w,move,E,Fintype.sum_prod_type,Matched.pureRow]
  · have hlen : l.length = 2*n := by simp [l,two_mul]
    rw [←hlen]
    exact run q b s

#print axioms block_run
end
end Review.Manuscript.Observed

