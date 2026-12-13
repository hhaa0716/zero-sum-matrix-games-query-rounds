import Batch2Predictable
import Batch2Side

/-! Deriving the padded proof data from a single public run. -/
namespace Batch2
open Clock Finset Real
open scoped Classical
noncomputable section

structure Trace (Ω I : Type) where
  X : Ω → I → ℝ
  w : Ω → ℝ
  v : ℕ → Ω → I → ℝ
  Z : ℕ → Ω → I → ℝ
  O : ℕ → Ω → ℝ

variable {Ω H I : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {F : ℕ → Ω → H} {d : Ω → ℕ → ℕ}
variable {T B K : ℕ} {S R : Trace Ω I}

def asSide (T B K : ℕ) (F : ℕ → Ω → H) (d : Ω → ℕ → ℕ)
    (S : Trace Ω I) : Side Ω H I where
  X := S.X
  w := S.w
  v := S.v
  Z := S.Z
  O := S.O
  W := fun b j => atTime S.Z (tau T B K d b j)
  hidden := delayedSlot T B K d S.O
  blockView := fun b j => atTime F (tau T B K d b j)
  blockVec := fun b j => atTime S.v (tau T B K d b j)

structure Play (μ : Ω → ℝ) (F : ℕ → Ω → H) (T B K : ℕ) (d : Ω → ℕ → ℕ)
    (S R : Trace Ω I) : Prop where
  prob : ∀ x, Prob (S.X x)
  value : ∀ x, S.w x ∈ Set.Icc (0:ℝ) 1
  coeff : ∀ t x i, S.v t x i ∈ Set.Icc (0:ℝ) 1
  fit : ∀ t < T, ∀ x, S.w x ≤ E (S.X x) (S.v t x)
  post : ∀ t ≤ T, Post μ S.X (F t) (S.Z t)
  flag : ∀ t x, S.O t x = 0 ∨ S.O t x = 1
  observe : ∀ t < T, Known (F (t+1)) (S.O t)
  revealed : ∀ t < T, Known (F (t+1)) (mask S.O S.v t)
  union : ∀ x t, 1-S.O t x ≤ d x t
  law : Odds μ F T B K d S.O R.Z
  shown : ∀ b x y, let t := start T B K (d x) (b+1)
    F t x = F t y → ∀ j < t, S.v j x = S.v j y

omit [Fintype I] [Fintype Ω] in
theorem flag_sum {O : ℕ → Ω → ℝ}
    (hi : ∀ x i, d x i ≤ 1) (sub : ∀ x i, 1-O i x ≤ d x i) (T B K b : ℕ) (x : Ω) :
    ∑ j ∈ range B, delayedSlot T B K d O b j x ≤ K := by
  let f := fun i => (d x i:ℝ)
  have le : ∑ j ∈ range B, delayedSlot T B K d O b j x ≤
      ∑ j ∈ range B, if slot T B K (d x) b j < start T B K (d x) (b+1)
      then f (slot T B K (d x) b j) else 0 := by
    apply sum_le_sum
    intro j _
    unfold delayedSlot runSlot tau
    split
    · exact sub x _
    · exact le_rfl
  apply le.trans
  rw [slot_sum,sub_le_iff_le_add,add_comm (K:ℝ)]
  unfold f
  have cap := capped T B K (d x) (hi x) b
  unfold totalFlag at cap
  exact_mod_cast cap

omit [Fintype I] [Fintype Ω] in
theorem reindex (T : ℕ) (hB : 0 < B) (hK : 0 < K) (d : Ω → ℕ → ℕ)
    (O : ℕ → Ω → ℝ) (x : Ω) (g : ℕ → ℝ) :
    ∑ t ∈ range T, (1-O t x)*g t = ∑ b ∈ range T, ∑ j ∈ range B,
      delayedSlot T B K d O b j x*g (tau T B K d b j x) := by
  rw [cover T hB hK (d x) (fun t => (1-O t x)*g t)]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  unfold delayedSlot runSlot tau
  split <;> simp

theorem Play.legal (s : Play μ F T B K d S R) (pub : Public F d)
    (hμ : Prob μ) (hB : 0 < B) (hK : 0 < K) (hi : ∀ x i, d x i ≤ 1) :
    Legal μ F T T B K (asSide T B K F d S) (asSide T B K F d R) := by
  refine ⟨s.prob,s.value,fun t _ => s.coeff t,s.fit,fun t h => s.post t h.le,
    fun t _ => s.flag t,s.observe,s.revealed,post_blocks pub s.post B K,
    fun b _ j _ => known_flag pub s.observe B K b j,?_,?_,
    fun b _ => flag_sum hi s.union T B K b,
    fun b _ j _ => reindex_odds pub hμ s.law b j,?_,
    fun b _ j _ i => known_reveal pub s.observe s.shown b j i,?_,?_⟩
  · intro b _ j _ x
    change 0 ≤ delayedSlot T B K d S.O b j x
    unfold delayedSlot
    split
    · rcases s.flag (tau T B K d b j x) x with h|h <;> simp [h]
    · exact le_rfl
  · intro b _ j _ x
    change delayedSlot T B K d S.O b j x ≤ 1
    unfold delayedSlot
    split
    · rcases s.flag (tau T B K d b j x) x with h|h <;> simp [h]
    · norm_num
  · intro b _ j _ x i
    have h := s.coeff (tau T B K d b j x) x i
    exact (abs_of_nonneg h.1).le.trans h.2
  · intro b _ j _ x
    simp only [asSide,delayedSlot,atTime]
    split
    · rename_i act
      apply mul_le_mul_of_nonneg_left (s.fit _ (live_lt act) x)
      rcases s.flag (tau T B K d b j x) x with h|h <;> simp [h]
    · simp
  · intro x g
    exact reindex T hB hK d S.O x (fun t => g (S.Z t x) (S.v t x))

omit [Fintype Ω] [Fintype I] in
theorem delay_eq (T : ℕ) (hB : 0 < B) (hK : 0 < K) (d : Ω → ℕ → ℕ)
    (S : Trace Ω I) (F : ℕ → Ω → H) (x : Ω) :
    ∑ t ∈ range T, (1-S.O t x) = delays T B (asSide T B K F d S) x := by
  simpa only [mul_one,delays,asSide] using reindex T hB hK d S.O x (fun _ => 1)

variable [Nonempty I]
theorem block_expectation (s : Play μ F T B K d S R) (r : Play μ F T B K d R S)
    (pub : Public F d) (hμ : Prob μ) (full : ∀ x, 0 < μ x)
    (hB : 0 < B) (hK : 0 < K) (hi : ∀ x i, d x i ≤ 1)
    (join : ∀ x t, (d x t:ℝ) ≤ (1-S.O t x)+(1-R.O t x)) :
    E μ (fun x => used T B K (d x)) ≤
      1+(T:ℝ)/B + (10*B*log (Fintype.card I))/K := by
  have ds := expected_delays hμ full (s.legal pub hμ hB hK hi) (r.legal pub hμ hB hK hi)
  have dr := expected_delays hμ full (r.legal pub hμ hB hK hi) (s.legal pub hμ hB hK hi)
  have unions : E μ (fun x => (totalFlag (d x) T:ℝ)) ≤ 10*B*log (Fintype.card I) := by
    have p (x : Ω) : (totalFlag (d x) T:ℝ) ≤
        delays T B (asSide T B K F d S) x + delays T B (asSide T B K F d R) x := by
      rw [← delay_eq T hB hK d S F x,← delay_eq T hB hK d R F x,← sum_add_distrib,totalFlag,
        Nat.cast_sum]
      exact sum_le_sum fun i _ => join x i
    apply (E_mono hμ p).trans
    rw [E_add]
    linarith
  apply (E_mono hμ (fun x => used_bound T hB hK (d x))).trans
  rw [E_add,E_const hμ]
  apply add_le_add le_rfl
  have e : E μ (fun x => (totalFlag (d x) T:ℝ)/K) =
      E μ (fun x => (totalFlag (d x) T:ℝ))/K := by
    unfold E
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact div_le_div_of_nonneg_right unions (Nat.cast_nonneg K)

#print axioms Play.legal
#print axioms block_expectation
end
end Batch2

