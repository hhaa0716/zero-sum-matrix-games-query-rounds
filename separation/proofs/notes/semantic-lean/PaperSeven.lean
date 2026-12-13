import M5OpenSeven

/-!
Lemma 7. This supplement extracts the observable guarantee at *all* visited
prefixes from the stronger terminal certificate, without assuming independent
draws for different labels. It includes the first overflowing state. An
external rule may be specialized to the input and its own finite tape in the
analysis. This is a probability comparison, not a compiler for arbitrary
programs or a grant of extra input access.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n K N T t : ℕ} {W H α : ℝ} {D u : Team n} {A : Board n} {x : Page n K}

/-- The two tests at the current prefix. The second one uses the original board. -/
def atPrefix (D u : Team n) (A : Board n) (t : ℕ) (x : Page n K) : Prop :=
  ((u.card:ℝ)+(tagged D x).card ≤ 32*limit n/log n) ∧
  ∀ i ∈ D, tally A x.F i 0 t < 8

/-- Retain all earlier gain tests so that we can propagate certificates backwards. -/
def through (D u : Team n) (A : Board n) (t : ℕ) (x : Page n K) : Prop :=
  ((u.card:ℝ)+(tagged D x).card ≤ 32*limit n/log n) ∧
  ∀ i ∈ D, ∀ j ≤ t, tally A x.F i 0 j < 8

theorem through.now (h : through D u A t x) : atPrefix D u A t x :=
  ⟨h.1, fun i hi => h.2 i hi t le_rfl⟩

/-- The old entries cannot change. A label whose score has crossed 1 stays
tagged, including on the transition that triggers an overflow. -/
theorem through.prev {y : Result n K} {z : Label n → ℝ} {extra : Team n}
    (h : through D u A (t+1) (append D t x y z extra)) : through D u A t x := by
  have inc : tagged D x ⊆ tagged D (append D t x y z extra) := by
    intro i hi
    obtain ⟨di, gt⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨di, ?_⟩
    change 1 < add (x.r i) (z i)
    rwa [add, if_pos gt]
  refine ⟨(add_le_add le_rfl (Nat.cast_le.mpr (card_le_card inc))).trans h.1, ?_⟩
  intro i hi j hj
  have old : tally A (append D t x y z extra).F i 0 j = tally A x.F i 0 j := by
    apply sum_congr rfl
    intro l hl
    have lt := ((mem_Ico.mp hl).2.trans_le hj).ne
    simp only [append, Function.update_of_ne lt]
  rw [← old]
  exact h.2 i hi j (hj.trans (Nat.le_succ _))

variable [NeZero n] {Y : Type}

/-- Risk that at least one visited prefix fails. We accumulate a conjunction,
never stop the algorithm on this analytical test, and check the terminal
prefix as well. The same draw b is used in both the screen and the update. -/
def prefixRisk (C : chooser n T K N) (R : External Y n T K W) (D u : Team n)
    (A : Board n) : ℕ → ℕ → Page n K → Y → Prop → ℝ
  | 0,t,x,_,past => mark (¬ (past ∧ atPrefix D u A t x))
  | j+1,t,x,y,past =>
    if h : eligible T N t x.I ∧ R.halt y t x = false then
      E (C t x.I h.1).val fun g =>
        E (tuple (samples W T) (uniform K)) fun b =>
          let e := R.extend y t x (tool g) b
          prefixRisk C R D u A j (t+1) (plus D t x (tool g) b (grid T A) e.2) e.1
            (past ∧ atPrefix D u A t x)
    else mark (¬ (past ∧ atPrefix D u A t x))

theorem prefixRisk_le (C : chooser n T K N) (R : External Y n T K W) (hk : 0<K)
    (cap : ∀ k (p : Page n K), passed T k W H D u A p →
      (u.card:ℝ)+(tagged D p).card ≤ fraction n * limit n)
    (j t : ℕ) (x : Page n K) (y : Y) (past : Prop)
    (prior : through D u A t x → past) :
    prefixRisk C R D u A j t x y past ≤ fail C R H D u A j t x y := by
  have close (l : ℕ) (v : Page n K) (q : Prop) (hq : through D u A l v → q) :
      mark (¬ (q ∧ atPrefix D u A l v)) ≤ mark (¬ passed T l W H D u A v) := by
    apply mark_mono
    intro no ok
    have h : through D u A l v :=
      ⟨by simpa only [fraction, div_mul_eq_mul_div] using cap l v ok, ok.2.2⟩
    exact no ⟨hq h, h.now⟩
  induction j generalizing t x y past with
  | zero =>
    rw [prefixRisk, fail]
    exact close _ _ _ prior
  | succ j ih =>
    rw [prefixRisk, fail]
    split
    next h =>
      apply E_mono (C t x.I h.1).property.1
      intro g
      apply E_mono (iid_prob (uniform_prob hk) _)
      intro b
      apply ih
      intro hn
      exact ⟨prior (through.prev hn), (through.prev hn).now⟩
    next => exact close _ _ _ prior

/-- Lemma 7 in prefix form. The chooser precedes D, the initial set, the
fixed board and the external tape. For each external tape value the state
rule is deterministic and may depend on the fixed board in this analysis.
The law of the initial sample and all subsequent fresh draws is unchanged.
Only the designated screen's additional requests are charged here. -/
theorem lemma7_prefixes (hu : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 →
      let T := time s
      let W := Fine.W n T
      let K := size n T
      let m := ⌈quota n⌉₊
      ∃ C : chooser n T K (limit n), ∀ (D init : Team n),
        init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊ →
        T*(samples W T*(D.card:ℝ)) ≤ 257*D.card*T^2*log W ∧
        ∀ (A : Board n), (∀ c,A c∈Set.Icc (0:ℚ) 1) →
          ∀ (Ω Y : Type) [Fintype Ω] (μ : Ω → ℝ), Prob μ →
          ∀ (R : Ω → External Y n T K W) (y : Ω → (Fin m → Label n) → Y),
          E μ (fun w => E (tuple m (lawLabel n)) (fun b =>
            prefixRisk C (R w) D (addSeed init b) A T 0
              (fresh (addSeed init b) K) (y w b) True)) ≤ 4100/log n := by
  filter_upwards [lemma7_open hu, pools hu] with n open7 pl
  intro nz s hs su T W K m
  obtain ⟨C, bound⟩ := open7 s hs su
  refine ⟨C, ?_⟩
  intro D init small
  obtain ⟨costBound, riskBound, roomBound⟩ := bound D init
  refine ⟨costBound, ?_⟩
  intro A ha Ω Y _ μ hp R y
  apply le_trans (E_mono hp (g := fun _ => failure n) _)
  · rw [E_const hp]
    exact le_rfl
  intro w
  apply le_trans _ (riskBound Y (R w) A ha (y w))
  apply E_mono (iid_prob (probLabel (n:=n)) m)
  intro b
  exact prefixRisk_le C (R w) (pl s hs su).kl
    (fun k p => roomBound small b p A k) T 0 _ _ True (fun _ => trivial)

#print atPrefix
#print prefixRisk
#check lemma7_prefixes
#print axioms lemma7_prefixes
#print axioms through.prev
#print axioms prefixRisk_le

end
end Review.Scan.OpenRule
