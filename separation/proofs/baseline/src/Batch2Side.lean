import Batch2Ordinary
import Batch2Delayed

/-! Padded block indexing. A slot that was never used has time index T
or larger and no delay. The coverage law is a finite sum change of index
on each path, applying only to actually played steps. -/
namespace Batch2
open Finset Real
noncomputable section

structure Side (Ω H I : Type) where
  X : Ω → I → ℝ
  w : Ω → ℝ
  v : ℕ → Ω → I → ℝ
  Z : ℕ → Ω → I → ℝ
  O : ℕ → Ω → ℝ
  W : ℕ → ℕ → Ω → I → ℝ
  hidden : ℕ → ℕ → Ω → ℝ
  blockView : ℕ → ℕ → Ω → H
  blockVec : ℕ → ℕ → Ω → I → ℝ

variable {Ω H I : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → H}
variable {T B M K : ℕ} {S R : Side Ω H I}

def shortfall (μ : Ω → ℝ) (T : ℕ) (S : Side Ω H I) :=
  ∑ t ∈ range T, E μ (fun x => S.w x - E (S.Z t x) (S.v t x))

def delays (M B : ℕ) (S : Side Ω H I) (x : Ω) :=
  ∑ b ∈ range M, ∑ j ∈ range B, S.hidden b j x

structure Legal (μ : Ω → ℝ) (F : ℕ → Ω → H) (T M B K : ℕ)
    (S R : Side Ω H I) : Prop where
  prob : ∀ x, Prob (S.X x)
  value : ∀ x, S.w x ∈ Set.Icc (0:ℝ) 1
  coeff : ∀ t < T, ∀ x i, S.v t x i ∈ Set.Icc (0:ℝ) 1
  fit : ∀ t < T, ∀ x, S.w x ≤ E (S.X x) (S.v t x)
  post : ∀ t < T, Post μ S.X (F t) (S.Z t)
  flag : ∀ t < T, ∀ x, S.O t x = 0 ∨ S.O t x = 1
  observe : ∀ t < T, Known (F (t+1)) (S.O t)
  revealed : ∀ t < T, Known (F (t+1)) (mask S.O S.v t)
  blocks : Blocks μ S.X S.blockView S.W B
  announce : ∀ b < M, ∀ j < B, Known (S.blockView b (j+1)) (S.hidden b j)
  range0 : ∀ b < M, ∀ j < B, ∀ x, 0 ≤ S.hidden b j x
  range1 : ∀ b < M, ∀ j < B, ∀ x, S.hidden b j x ≤ 1
  cap : ∀ b < M, ∀ x, ∑ j ∈ range B, S.hidden b j x ≤ (K:ℝ)
  odds : ∀ b < M, ∀ j < B, E μ (S.hidden b j) ≤
      E μ (fun x => rate (R.W b 0 x) (R.W b j x))
  unit : ∀ b < M, ∀ j < B, ∀ x i, |S.blockVec b j x i| ≤ 1
  shown : ∀ b < M, ∀ j < B, ∀ i, Known (S.blockView b B)
    (fun x => S.hidden b j x * S.blockVec b j x i)
  witness : ∀ b < M, ∀ j < B, ∀ x, S.hidden b j x * S.w x ≤
      S.hidden b j x * reward (S.X x) (S.blockVec b j x)
  cover : ∀ x (g : (I → ℝ) → (I → ℝ) → ℝ),
    ∑ t ∈ range T, (1-S.O t x)*g (S.Z t x) (S.v t x) =
      ∑ b ∈ range M, ∑ j ∈ range B,
        S.hidden b j x*g (S.W b j x) (S.blockVec b j x)

theorem split_steps (s : Legal μ F T M B K S R) :
    shortfall μ T S = ordinaryLoss μ S.O S.w S.Z S.v T +
      ∑ b ∈ range M, ∑ j ∈ range B, E μ (fun x => S.hidden b j x *
        (S.w x - reward (S.W b j x) (S.blockVec b j x))) := by
  unfold shortfall ordinaryLoss
  rw [← E_range,← E_range]
  have ee : (∑ b ∈ range M, ∑ j ∈ range B, E μ (fun x => S.hidden b j x *
      (S.w x - reward (S.W b j x) (S.blockVec b j x)))) =
      E μ (fun x => ∑ b ∈ range M, ∑ j ∈ range B, S.hidden b j x *
        (S.w x - reward (S.W b j x) (S.blockVec b j x))) := by
    simp only [E_range]
  rw [ee,← E_add]
  apply congrArg (E μ)
  funext x
  have h := s.cover x (fun z v => S.w x - reward z v)
  rw [← h,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  unfold E reward;ring

variable [Nonempty I]
theorem expected_delays (hμ : Prob μ) (full : ∀ x, 0 < μ x)
    (s : Legal μ F T M B K S R) (r : Legal μ F T M B K R S) :
    E μ (delays M B S) ≤ 5*B*log (Fintype.card I) := by
  unfold delays
  simp only [E_range]
  exact all_counts hμ full r.blocks s.odds

theorem shortfall_bound (k : Kernel μ F P T) (full : ∀ x, 0 < μ x)
    (s : Legal μ F T M B K S R) (r : Legal μ F T M B K R S)
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) (hK : 1 ≤ K) {U : ℝ} (hu : 0 < U)
    (res : resolution (Fintype.card I) T ≤ U)
    (params : (B:ℝ)*K*(log (Fintype.card I))^2 ≤ U^2) : shortfall μ T S ≤ 970*U := by
  have ord := ordinary_total k s.prob s.value s.coeff s.fit s.post s.flag s.observe s.revealed ht hnt
  have del := delayed_total k.prob full s.blocks r.blocks s.announce s.range0 s.range1
    s.cap s.odds s.unit s.shown s.witness hK hu params
  rw [split_steps s]
  apply (add_le_add ord del).trans
  linarith

/-- Conditional equality of the players' total expected reward suffices.
The input can be sampled first; it need not be part of the public history. -/
theorem expected_gap (k : Kernel μ F P T) (full : ∀ x, 0 < μ x)
    (s : Legal μ F T M B K S R) (r : Legal μ F T M B K R S)
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) (hK : 1 ≤ K) {U : ℝ} (hu : 0 < U)
    (res : resolution (Fintype.card I) T ≤ U)
    (params : (B:ℝ)*K*(log (Fintype.card I))^2 ≤ U^2)
    (pay : ∀ t < T, E μ (fun x => E (S.Z t x) (S.v t x) + E (R.Z t x) (R.v t x)) = 1) :
    E μ (fun x => S.w x + R.w x - 1) ≤ 1940*U/T := by
  have id : T * E μ (fun x => S.w x+R.w x-1) = shortfall μ T S + shortfall μ T R := by
    unfold shortfall
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range T, E μ (fun x => S.w x+R.w x-1) := by
        simp [nsmul_eq_mul]
      _ = _ := by
        apply sum_congr rfl
        intro t h
        have e := pay t (mem_range.mp h)
        rw [E_add] at e
        rw [E_sub,E_sub,E_sub,E_const k.prob,E_add]
        linarith
  apply (le_div_iff₀ (by positivity : 0 < (T:ℝ))).mpr
  rw [mul_comm,id]
  linarith [shortfall_bound k full s r ht hnt hK hu res params,
    shortfall_bound k full r s ht hnt hK hu res params]

#print axioms split_steps
#print axioms expected_gap
#print axioms expected_delays
end
end Batch2

