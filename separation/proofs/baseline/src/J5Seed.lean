import J5Ready
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Filter
variable [NeZero n]

def Draws (n T K m : ℕ) (H e : ℝ) :=
  (∀ f : Path n m, guarded (team f) ∧ (team f).card ≤ 2*m) ∧
  (∀ A : Board n, E (tuple m (pairProb n)) (fun f => mark (¬ Cover T K H A (team f))) ≤ e) ∧
  ∀ J : ℕ, Can 0 0 e (fun (a : Grid n J) (u : Team n) =>
    guarded u ∧ u.card ≤ 2*m ∧ Cover T K H (board a) u)

theorem draws (hm : 0 < m)
    (bound : (T+1:ℝ)*exp (T*K*(2*log n)-m*(H/(2*n))) ≤ e) :
    Draws n T K m H e := by
  refine ⟨fun f => ⟨retained hm f,card f⟩,fun A => (cover A).trans bound,fun J => ?_⟩
  apply Can.random _ (iid_prob (prob (n:=n)) m) (fun f => Plan.pure (team f))
  intro a
  refine le_trans ?_ ((cover (board a)).trans bound)
  apply E_mono (iid_prob prob m)
  intro f
  have g := retained hm f
  have sz := card f
  by_cases h : Cover T K H (board a) (team f) <;>
    simp [Plan.bad,Plan.pure,paid,mark,g,sz,h]

omit [NeZero n] in
theorem first (engine : Ready n T K) (ht : 0<T) (hJ : 0<J)
    (hm : 0<m) (cap : 2*m ≤ N) (W : Weights n) (hW : Healthy W) (f : Path n m)
    (w : Grid n J → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ stageCost n T K N) ∧
      E w (fun a => if Cert T 0 ⟨W,team f⟩ a (P.out a) then loss (P.out a).W else 1) ≤
        (∑ a,w a)*(loss W+stageRisk n K) :=
  engine.2 hJ ht _ ⟨hW,retained hm f,(card f).trans cap⟩ w hw

omit [NeZero n] in
theorem supply {α : ℝ} (_ha : 0<α) (ha' : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α)≤s → s<1 →
      let T := time s
      let K := size n T
      let ν := (1/2-α)/2
      let H := (n:ℝ)^(1-ν)
      Ready n T K ∧ Draws n T K ⌈H⌉₊ H (1/(n:ℝ)) ∧
        (T:ℝ)*stageRisk n K ≤ 4000/log n := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),lg.eventually (eventually_ge_atTop (10:ℝ)),
    Matched.dominates (by norm_num : (0:ℝ)<1/80) (by norm_num : (0:ℝ)<100),
    Matched.dominates (by linarith : 0<(1/2-α)/2) (by norm_num : (0:ℝ)<100000)]
      with n hn h0 hl hsmall
  intro _ s hs hs1
  have h1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  obtain ⟨ht,hu,_,_⟩ := at_time h1 hs hs1
  have w := hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 ha'.le) (by norm_num))
  refine ⟨ready (staged h0 ht hl w), draws (Nat.ceil_pos.mpr (by positivity)) ?_,
    cheap h0 h1 hl ht w⟩
  exact seed_risk h0 h1 ht (stage_length h0 ht).1 (seed_budget h0 h1 ht hu hsmall)

#print axioms draws
#print axioms supply
#print axioms first
end
end Review.Engine.Paired