import SingleLog.BlockStopped
import SingleLog.BlockStage
import SingleLog.BlockScale

/-! Uniform independent ballot blocks with a new controller selected after
each completed rectangle. The macro state may contain new scan scores and
retained sets. Its wealth coordinates continue across the block boundary. -/
namespace Paper01.SingleLog.AdaptiveBallotBlocks
open PrivateTape RoundedTrajectory Finset
open scoped Classical BigOperators
noncomputable section

variable {I S : Type*} [Fintype I] [DecidableEq I]

private noncomputable instance blockFintype {b K H M : ℕ} :
    Fintype (Fin b → Fin K → Pair I H M) := by
  letI : Fintype (Fin K → Pair I H M) := inferInstance
  infer_instance

private def price (B : ℝ) (p : Prop) : ℝ := if p then B else 0

private theorem mono {U : Type*} [Fintype U] {f g : U → ℝ} (h : ∀ u, f u ≤ g u) :
    uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => h u) (Nat.cast_nonneg _)

private theorem uniform_mul {U : Type*} [Fintype U] (c : ℝ) (f : U → ℝ) :
    uniform (fun u => c*f u) = c*uniform f := by
  unfold uniform
  rw [← mul_sum]
  ring

omit [DecidableEq I] in
private theorem total_nonneg (t : ℕ) (s : State I Unit) (hs : valid t s) : 0 ≤ total s := by
  have pos : (0:ℝ) ≤ 1/(2:ℝ)^t := by positivity
  exact add_nonneg (sum_nonneg fun i _ => pos.trans (hs.1 i).1)
    (sum_nonneg fun j _ => pos.trans (hs.2 j).1)

private theorem block_bound {H M K T : ℕ} (hH : 2^M ≤ H) (η : ℝ)
    (hη : 0 ≤ η ∧ η ≤ 1/2)
    (wealth : S → State I Unit) (ctrl : ℕ → S → Controller I Unit)
    (advance : ℕ → S → (Fin K → Pair I H M) → S)
    (ok : ℕ → S → Prop)
    (nextOk : ∀ a<T, ∀ x, ok a x → ∀ u, ok (a+1) (advance a x u))
    (continues : ∀ a<T, ∀ x, ok a x → ∀ u, wealth (advance a x u) =
      BlockStopped.micro hH η (ctrl a x) (wealth x) (BlockStopped.stream u) (a*K) K)
    (B : ℝ) (hB : 0 ≤ B) (limit : T*K ≤ M)
    (b a : ℕ) (x : S) (remaining : a+b ≤ T) (good : ok a x)
    (hv : valid (a*K) (wealth x)) :
    let hit t z u := BlockStopped.hit hH η (ctrl t z) (wealth z) (t*K) B u
    uniform (fun w : Fin b → Fin K → Pair I H M =>
      price B (BlockStage.occurs advance hit b a x w)) ≤
      (1+η*((2:ℝ)^M/H))^(b*K)*total (wealth x) := by
  let hit t z (u : Fin K → Pair I H M) :=
    BlockStopped.hit hH η (ctrl t z) (wealth z) (t*K) B u
  let c : ℝ := 1+η*((2:ℝ)^M/H)
  have onec : 1 ≤ c := by
    exact le_add_of_nonneg_right (mul_nonneg hη.1 (by positivity))
  have c0 := zero_le_one.trans onec
  change uniform (fun w => price B (BlockStage.occurs advance hit b a x w)) ≤ c^(b*K)*_
  induction b generalizing a x with
  | zero =>
    simpa [BlockStage.occurs, price,uniform_const] using total_nonneg _ _ hv
  | succ b ih =>
    have ha : a < T := by omega
    have haK : a*K+K ≤ M := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right K (by omega : a+1 ≤ T)).trans limit
    let z (u : Fin K → Pair I H M) :=
      BlockStopped.stopped hH η (ctrl a x) (wealth x) (a*K) B u
    let g (u : Fin K → Pair I H M) (v : Fin b → Fin K → Pair I H M) :=
      price B (hit a x u ∨ BlockStage.occurs advance hit b (a+1) (advance a x u) v)
    have split : uniform (fun w : Fin (b+1) → Fin K → Pair I H M =>
        price B (BlockStage.occurs advance hit (b+1) a x w)) =
        uniform (fun u => uniform (g u)) := by
      rw [IndexedTape.uniform_succ]
      congr 1
    rw [split]
    have inner (u) : uniform (g u) ≤ c^(b*K)*z u := by
      by_cases h : hit a x u
      · have ub := BlockStopped.hit_le hH η (ctrl a x) (wealth x) (a*K) B u h
        have z0 : 0 ≤ z u := hB.trans ub
        have eq : uniform (g u) = B := by simp [g,h,price,uniform_const]
        rw [eq]
        exact ub.trans (le_mul_of_one_le_left z0 (one_le_pow₀ onec))
      · have v' := BlockStopped.terminal_valid hH η (ctrl a x) (wealth x)
          (BlockStopped.stream u) (a*K) K hη hv
        have valid' : valid ((a+1)*K) (wealth (advance a x u)) := by
          rw [continues a ha x good u, Nat.succ_mul]
          exact v'
        have later := ih (a+1) (advance a x u) (by omega) (nextOk a ha x good u) valid'
        have quiet := BlockStopped.quiet_eq hH η (ctrl a x) (wealth x) (a*K) B u h
        have zz : z u = total (wealth (advance a x u)) := by
          rw [continues a ha x good u]
          exact quiet
        simpa only [g,h,false_or,zz] using later
    calc
      _ ≤ uniform (fun u => c^(b*K)*z u) := mono inner
      _ = c^(b*K)*uniform z := uniform_mul _ _
      _ ≤ c^(b*K)*(c^K*total (wealth x)) :=
        mul_le_mul_of_nonneg_left
          (BlockStopped.expected hH η (ctrl a x) (wealth x) (a*K) B K hη haK hv)
          (pow_nonneg c0 _)
      _ = c^((b+1)*K)*total (wealth x) := by rw [Nat.succ_mul, pow_add]; ring

/-- The estimate concerns every microstep of each actual adaptive block on
the same fixed finite private tape, including the final rectangle. -/
theorem probability {H K T n : ℕ} (hH : 2^(T*K) ≤ H) (η : ℝ)
    (hη : 0 ≤ η ∧ η ≤ 1/2) (hn : 0<n) (hM : 0<T*K)
    (enough : 64*(T*K)*(2*n)^3*2^(T*K) ≤ H)
    (wealth : S → State I Unit) (ctrl : ℕ → S → Controller I Unit)
    (advance : ℕ → S → (Fin K → Pair I H (T*K)) → S)
    (ok : ℕ → S → Prop) (start : S) (initialOk : ok 0 start)
    (ones : wealth start = ⟨fun _ => 1, fun _ => 1, ()⟩)
    (nextOk : ∀ a<T, ∀ x, ok a x → ∀ u, ok (a+1) (advance a x u))
    (continues : ∀ a<T, ∀ x, ok a x → ∀ u, wealth (advance a x u) =
      BlockStopped.micro hH η (ctrl a x) (wealth x) (BlockStopped.stream u) (a*K) K) :
    let B := 32*(Fintype.card I : ℝ)*(2*(n:ℝ))^3
    let hit a x (u : Fin K → Pair I H (T*K)) :=
      BlockStopped.hit hH η (ctrl a x) (wealth x) (a*K) B u
    let bad (w : Fin T → Fin K → Pair I H (T*K)) :=
      ∃ a : Fin T, hit a.val (BlockStage.stepNat advance start (BlockStage.streamNat w) a.val) (w a)
    let p := uniform (fun w => if bad w then (1:ℝ) else 0)
    p ≤ 1/(8*(2*(n:ℝ))^3) ∧ p ≤ 1/64 := by
  let B := 32*(Fintype.card I : ℝ)*(2*(n:ℝ))^3
  let hit a x (u : Fin K → Pair I H (T*K)) :=
    BlockStopped.hit hH η (ctrl a x) (wealth x) (a*K) B u
  let crossing (w : Fin T → Fin K → Pair I H (T*K)) :=
    BlockStage.occurs advance hit T 0 start w
  let p := uniform (fun w => if crossing w then (1:ℝ) else 0)
  have v0 : valid (0*K) (wealth start) := by rw [ones]; simp [valid,inRange]
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have bound := block_bound hH η hη wealth ctrl advance ok nextOk continues B b0 le_rfl
    T 0 start (by omega) initialOk v0
  have eq : p * B = uniform (fun w => price B (crossing w)) := by
    rw [mul_comm]
    unfold p
    rw [←uniform_mul]
    congr 1
    funext w
    by_cases h : crossing w <;> simp [price,h]
  have base : total (wealth start) = 2*(Fintype.card I:ℝ) := by
    rw [ones]; simp [total,two_mul]
  have : Nonempty I := ⟨((ctrl 0 start).rows_ne 0 (wealth start)).choose⟩
  have result := BlockScale.probability hn hM (by positivity : 0 < (Fintype.card I:ℝ))
    hη enough (show p*B ≤ _*(2*(Fintype.card I:ℝ)) by rw [eq,←base]; exact bound)
  let bad (w : Fin T → Fin K → Pair I H (T*K)) :=
    ∃ a : Fin T, hit a.val (BlockStage.stepNat advance start (BlockStage.streamNat w) a.val) (w a)
  have event_eq : (fun w => if bad w then (1:ℝ) else 0) =
      (fun w => if crossing w then (1:ℝ) else 0) := by
    funext w
    have same : bad w ↔ crossing w := (BlockStage.occurs_iff advance hit start w).symm
    by_cases yes : bad w
    · simp [yes,same.mp yes]
    · simp [yes,mt same.mpr yes]
  change uniform (fun w => if bad w then (1:ℝ) else 0) ≤ _ ∧
    uniform (fun w => if bad w then (1:ℝ) else 0) ≤ _
  rw [event_eq]
  exact result

#print axioms probability
end
end Paper01.SingleLog.AdaptiveBallotBlocks

