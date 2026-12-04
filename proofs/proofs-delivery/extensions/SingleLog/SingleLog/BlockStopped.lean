import SingleLog.RoundedTrajectory
import SingleLog.IndexedTape

/-! Stopping a finite block of actual rounded updates at its first strict
wealth crossing. All prefix tests, including the terminal test, refer to the
same fixed array of independent ballots. -/
namespace Paper01.SingleLog.BlockStopped
open RoundedTrajectory PrivateTape Finset
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {H M : ℕ}

def stream {P : Type*} [Nonempty P] {K : ℕ} (u : Fin K → P) (j : ℕ) : P :=
  if h : j < K then u ⟨j,h⟩ else Classical.choice inferInstance

def micro (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (ticket : ℕ → Pair I H M) (t : ℕ) : ℕ → State I Unit
  | 0 => x
  | j+1 => step hH C η (t+j) (micro hH η C x ticket t j) (ticket j)

/-- Arbitrary padding past the finite ballot block cannot change a prefix. -/
theorem micro_congr (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (p q : ℕ → Pair I H M) (t k : ℕ) (agree : ∀ j < k, p j = q j) :
    micro hH η C x p t k = micro hH η C x q t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [micro, micro, ih (fun j hj => agree j (by omega)), agree k (by omega)]

theorem terminal_valid (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit)
    (x : State I Unit) (ticket : ℕ → Pair I H M) (t k : ℕ) (hη : 0 ≤ η ∧ η ≤ 1/2)
    (hx : valid t x) : valid (t+k) (micro hH η C x ticket t k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact step_valid hH C hη (t+k) _ _ ih

def hit (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (t : ℕ) (B : ℝ) {K : ℕ} (u : Fin K → Pair I H M) : Prop :=
  ∃ j ≤ K, B < total (micro hH η C x (stream u) t j)

private def stoppedAux (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (B : ℝ) :
    (K : ℕ) → State I Unit → ℕ → (Fin K → Pair I H M) → ℝ
  | 0, x, _, _ => total x
  | K+1, x, t, u => if B < total x then total x else
      stoppedAux hH η C B K (step hH C η t x (u 0)) (t+1) (Fin.tail u)

def stopped (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (t : ℕ) (B : ℝ) {K : ℕ} (u : Fin K → Pair I H M) : ℝ :=
  stoppedAux hH η C B K x t u

private theorem stream_tail {P : Type*} [Nonempty P] {K : ℕ} (u : Fin (K+1) → P)
    (j : ℕ) : stream (Fin.tail u) j = stream u (j+1) := by
  by_cases h : j < K
  · have H : j+1 < K+1 := by omega
    simp [stream, Fin.tail, h, H]
  · have H : ¬j+1 < K+1 := by omega
    simp [stream, h, H]

private theorem micro_tail (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit)
    (x : State I Unit) (t : ℕ) {K : ℕ} (u : Fin (K+1) → Pair I H M) (j : ℕ) :
    micro hH η C x (stream u) t (j+1) =
    micro hH η C (step hH C η t x (u 0)) (stream (Fin.tail u)) (t+1) j := by
  induction j with
  | zero => simp [micro, stream]
  | succ j ih =>
    change step hH C η (t+(j+1)) (micro hH η C x (stream u) t (j+1)) (stream u (j+1)) =
      step hH C η (t+1+j)
        (micro hH η C (step hH C η t x (u 0)) (stream (Fin.tail u)) (t+1) j)
        (stream (Fin.tail u) j)
    rw [ih, stream_tail, show t+1+j = t+(j+1) by omega]

private theorem hit_succ (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit)
    (x : State I Unit) (t : ℕ) (B : ℝ) {K : ℕ} (u : Fin (K+1) → Pair I H M) :
    hit hH η C x t B u ↔ B < total x ∨
      hit hH η C (step hH C η t x (u 0)) (t+1) B (Fin.tail u) := by
  constructor
  · rintro ⟨j,hj,hv⟩
    cases j with
    | zero => exact Or.inl hv
    | succ j => exact Or.inr ⟨j,by omega,by rwa [← micro_tail]⟩
  · rintro (h | ⟨j,hj,hv⟩)
    · exact ⟨0,Nat.zero_le _,h⟩
    · exact ⟨j+1,by omega,by rwa [micro_tail]⟩

theorem hit_le (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (t : ℕ) (B : ℝ) {K : ℕ} (u : Fin K → Pair I H M) (h : hit hH η C x t B u) :
    B ≤ stopped hH η C x t B u := by
  induction K generalizing x t with
  | zero =>
    obtain ⟨j,hj,hv⟩ := h
    obtain rfl : j=0 := by omega
    exact hv.le
  | succ K ih =>
    by_cases hx : B < total x
    · simpa only [stopped, stoppedAux, if_pos hx] using hx.le
    · exact (show B ≤ stoppedAux hH η C B (K+1) x t u from by
        rw [stoppedAux,if_neg hx]
        exact ih _ _ _ (((hit_succ hH η C x t B u).mp h).resolve_left hx))

theorem quiet_eq (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (t : ℕ) (B : ℝ) {K : ℕ} (u : Fin K → Pair I H M) (h : ¬hit hH η C x t B u) :
    stopped hH η C x t B u = total (micro hH η C x (stream u) t K) := by
  induction K generalizing x t with
  | zero => rfl
  | succ K ih =>
    have q := not_or.mp (mt (hit_succ hH η C x t B u).mpr h)
    rw [stopped,stoppedAux,if_neg q.1,micro_tail]
    exact ih _ _ _ q.2

private theorem mean_mono {P : Type*} [Fintype P] {f g : P → ℝ} (h : ∀ i, f i ≤ g i) :
    uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem mean_mul {P : Type*} [Fintype P] (a : ℝ) (f : P → ℝ) :
    uniform (fun z => a * f z) = a * uniform f := by
  unfold uniform
  rw [← mul_sum]
  ring

theorem expected (hH : 2^M ≤ H) (η : ℝ) (C : Controller I Unit) (x : State I Unit)
    (t : ℕ) (B : ℝ) (K : ℕ) (hη : 0 ≤ η ∧ η ≤ 1/2) (ht : t+K ≤ M)
    (hx : valid t x) :
    uniform (fun u : Fin K → Pair I H M => stopped hH η C x t B u) ≤
      (1+η*((2:ℝ)^M/H))^K * total x := by
  let c := 1+η*((2:ℝ)^M/H)
  have hc : 1 ≤ c := by
    dsimp [c]
    have := mul_nonneg hη.1 (show 0 ≤ (2:ℝ)^M/H by positivity)
    linarith
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  change _ ≤ c^K * total x
  induction K generalizing x t with
  | zero => simp [stopped,stoppedAux,uniform_const]
  | succ K ih =>
    by_cases high : B < total x
    · have h0 : 0 ≤ 1/(2:ℝ)^t := by positivity
      have ht0 : 0 ≤ total x := add_nonneg
        (sum_nonneg fun i _ => h0.trans (hx.1 i).1) (sum_nonneg fun i _ => h0.trans (hx.2 i).1)
      simpa only [stopped,stoppedAux,if_pos high,uniform_const] using
        (le_mul_of_one_le_left ht0 (one_le_pow₀ hc) : total x ≤ c^(K+1)*total x)
    · rw [IndexedTape.uniform_succ]
      simp only [stopped,stoppedAux,if_neg high,Fin.cons_zero,Fin.tail_cons]
      calc
        _ ≤ uniform (fun p => c^K * total (step hH C η t x p)) :=
          mean_mono fun p => ih _ (t+1) (by omega) (step_valid hH C hη t x p hx)
        _ = c^K * uniform (fun p => total (step hH C η t x p)) := mean_mul .. 
        _ ≤ c^K * (c * total x) :=
          mul_le_mul_of_nonneg_left (step_drift hH C hη.1 (by omega) x hx) (pow_nonneg hc0 _)
        _ = c^(K+1)*total x := by rw [pow_succ]; ring

#print axioms expected
end
end Paper01.SingleLog.BlockStopped
