import SingleLog.FloorPairUpdate
import SingleLog.DriftBridgeReview
import SingleLog.RawWeightBounds

/-! Actual raw trajectory on a fixed finite product of ticket permutations.
The controller may remember the entire history, change both nonempty active
sets after each update, and choose the next bounded payoff table adaptively. -/
namespace Paper01.SingleLog.RoundedTrajectory
open PrivateTape PermutationSampler BallotUpdate FloorExpectation DriftBridgeReview
open Finset
open scoped BigOperators Classical
noncomputable section

structure State (I X : Type*) where
  row : I → ℝ
  col : I → ℝ
  history : X

structure Controller (I X : Type*) where
  rows : ℕ → State I X → Finset I
  cols : ℕ → State I X → Finset I
  rows_ne : ∀ t s, (rows t s).Nonempty
  cols_ne : ∀ t s, (cols t s).Nonempty
  payoff : ℕ → State I X → I → I → ℝ
  unit_pay : ∀ t s i j, 0 ≤ payoff t s i j ∧ payoff t s i j ≤ 1
  record : ℕ → State I X → I → I → X

variable {I X : Type*} [Fintype I] [DecidableEq I]

def total (s : State I X) := (∑ i, s.row i) + ∑ i, s.col i

def inRange (t : ℕ) (a : ℝ) : Prop := 1/(2:ℝ)^t ≤ a ∧ a ≤ (2:ℝ)^t

def valid (t : ℕ) (s : State I X) : Prop :=
  (∀ i, inRange t (s.row i)) ∧ ∀ j, inRange t (s.col j)

def choose {M H : ℕ} (hH : 2^M ≤ H) (a : Finset I) (ne : a.Nonempty)
    (w : I → ℝ) (p : Ballot I (H*2^M)) : I :=
  if h : ∀ i ∈ a, inRange M (w i) then
    (floorProfile a H w (ballot_counts a w ne hH h).1 (ballot_counts a w ne hH h).2).pick p
  else ne.choose

def updated (a : Finset I) (w f : I → ℝ) (η : ℝ) (i k : I) :=
  w k * (1 + η * (if k ∈ a then f k - f i else 0))

abbrev Pair (I : Type*) (H M : ℕ) := Ballot I (H*2^M) × Ballot I (H*2^M)

def step {M H : ℕ} (hH : 2^M ≤ H) (C : Controller I X) (η : ℝ)
    (t : ℕ) (s : State I X) (p : Pair I H M) : State I X :=
  let i := choose hH (C.rows t s) (C.rows_ne t s) s.row p.1
  let j := choose hH (C.cols t s) (C.cols_ne t s) s.col p.2
  let A := C.payoff t s
  ⟨updated (C.rows t s) s.row (fun a => A a j) η i,
   updated (C.cols t s) s.col (fun b => 1 - A i b) η j,
   C.record t s i j⟩

private theorem mass_after (a : Finset I) (w f : I → ℝ) (η : ℝ) (selected : I) :
    (∑ k, updated a w f η selected k) =
      afterSide a w (∑ k ∈ univ \ a, w k) η f selected := by
  unfold afterSide
  rw [← sum_sdiff a.subset_univ]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl (fun k hk => by simp [updated, (mem_sdiff.mp hk).2])
  · exact sum_congr rfl (fun k hk => by simp [updated, hk])

omit [Fintype I] in
private theorem range_after {t : ℕ} (a : Finset I) (w f : I → ℝ) {η : ℝ} (sel k : I)
    (hη : 0 ≤ η ∧ η ≤ 1/2) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hw : inRange t (w k)) : inRange (t+1) (updated a w f η sel k) := by
  apply RawWeightBounds.step_range hw hη
  by_cases h : k ∈ a
  · simp only [if_pos h]
    constructor <;> linarith [(hf k).1, (hf k).2, (hf sel).1, (hf sel).2]
  · simp [h]

theorem step_valid {M H : ℕ} (hH : 2^M ≤ H) (C : Controller I X) {η : ℝ}
    (hη : 0 ≤ η ∧ η ≤ 1/2) (t : ℕ) (s : State I X) (p : Pair I H M)
    (hs : valid t s) : valid (t+1) (step hH C η t s p) := by
  constructor
  · intro k
    exact range_after _ _ _ _ _ hη (fun i => C.unit_pay t s i _) (hs.1 k)
  · intro k
    apply range_after _ _ _ _ _ hη _ (hs.2 k)
    intro j
    have q := C.unit_pay t s (choose hH (C.rows t s) (C.rows_ne t s) s.row p.1) j
    constructor <;> linarith [q.1, q.2]

theorem step_drift {M H : ℕ} (hH : 2^M ≤ H) (C : Controller I X) {η : ℝ}
    (hη : 0 ≤ η) {t : ℕ} (ht : t ≤ M) (s : State I X) (hs : valid t s) :
    uniform (fun p => total (step hH C η t s p)) ≤
      (1+η*((2:ℝ)^M/H)) * total s := by
  let r := C.rows t s
  let c := C.cols t s
  have hr (i) (_ : i ∈ r) : inRange M (s.row i) := RawWeightBounds.weaken_range ht (hs.1 i)
  have hc (j) (_ : j ∈ c) : inRange M (s.col j) := RawWeightBounds.weaken_range ht (hs.2 j)
  have rq := ballot_counts r s.row (C.rows_ne t s) hH hr
  have cq := ballot_counts c s.col (C.cols_ne t s) hH hc
  let pr := ∑ i ∈ univ \ r, s.row i
  let pc := ∑ i ∈ univ \ c, s.col i
  have h0 : 0 ≤ 1/(2:ℝ)^t := by positivity
  have p0 : 0 ≤ pr+pc := add_nonneg (sum_nonneg fun i _ => h0.trans (hs.1 i).1)
    (sum_nonneg fun i _ => h0.trans (hs.2 i).1)
  have hh : 0 < H := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^M) hH
  have d := FloorPairUpdate.floor_pair_drift r c s.row s.col pr pc η (C.payoff t s)
    (C.unit_pay t s) p0 hη hh (fun i hi => (hr i hi).1) (fun j hj => (hc j hj).1)
    rq.1 cq.1 rq.2 cq.2
  have rr : pr+(∑ i ∈ r, s.row i) = ∑ i, s.row i := sum_sdiff r.subset_univ
  have cc : pc+(∑ i ∈ c, s.col i) = ∑ i, s.col i := sum_sdiff c.subset_univ
  have er : ∀ i ∈ C.rows t s, inRange M (s.row i) := hr
  have ec : ∀ i ∈ C.cols t s, inRange M (s.col i) := hc
  unfold total step
  simp only [mass_after, choose, dif_pos er, dif_pos ec]
  change _ ≤ (1+η*((2:ℝ)^M/H)) * ((∑ i, s.row i) + ∑ j, s.col j)
  rw [← rr, ← cc]
  convert d using 1
  ring

/-- The paper's raw first-ticket rule on every adaptive trajectory. The event
ranges over all microsteps, including those in the last rectangle. Its only
probabilistic input is the uniform realisation of the explicit ballot tape. -/
theorem raw_probability {M n H : ℕ} (hn : 0 < n) (hM : 0 < M) {η : ℝ}
    (hη : 0 ≤ η ∧ η ≤ 1/2) (C : Controller I X) (start : X)
    (enough : 64*M*(2*n)^3*2^M ≤ H) :
    let hH : 2^M ≤ H := le_trans (by
      have hn' : 0 < 64*M*(2*n)^3 := by positivity
      simpa using Nat.mul_le_mul_right (2^M) hn') enough
    let E : ℝ := Fintype.card I
    let s : State I X := ⟨fun _ => 1, fun _ => 1, start⟩
    frequency (step hH C η) total (32*E*(2*(n:ℝ))^3) M 0 s ≤
      1/(8*(2*(n:ℝ))^3) := by
  dsimp only
  let s : State I X := ⟨fun _ => 1, fun _ => 1, start⟩
  have hrange : valid 0 s := by simp [valid, inRange, s]
  have : Nonempty I := ⟨(C.rows_ne 0 s).choose⟩
  apply paper_probability _ total s valid hn hM (by positivity)
    hη.1 (by linarith [hη.2]) (by exact_mod_cast enough)
  · simp [total, s, two_mul]
  · exact hrange
  · intro t y hy
    have h0 : 0 ≤ 1/(2:ℝ)^t := by positivity
    exact add_nonneg (sum_nonneg fun i _ => h0.trans (hy.1 i).1)
      (sum_nonneg fun j _ => h0.trans (hy.2 j).1)
  · intro t _ y hy _ u
    exact step_valid _ C hη t y u hy
  · intro t ht y hy _
    exact step_drift _ C hη.1 ht.le y hy

#print axioms raw_probability
end
end Paper01.SingleLog.RoundedTrajectory
