import J5Rename
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

variable [NeZero n] (u : Bool → Fin n)

def ask (Q : Requests n J) : Requests n J :=
  fun a i => (Q (atGrid u a) i).map (cell u).toEmbedding

theorem agree_old (Q : Requests n J) (a b : Grid n J) (h : agree (ask u Q) a b t) :
    agree Q (atGrid u a) (atGrid u b) t := by
  intro i hi c hc
  exact h i hi (atCell u c) (mem_map.mpr ⟨c,hc,rfl⟩)

theorem bill (Q : Requests n J) (a : Grid n J) : paid (ask u Q) a t = paid Q (atGrid u a) t := by
  unfold paid
  exact sum_congr rfl (fun _ _ => card_map _)

def plan (P : Plan n J M (Result n K)) : Plan n J M (Result n K) where
  ask := ask u P.ask
  out := fun a => moveR u (P.out (atGrid u a))
  step := by
    intro i hi a b hab
    unfold ask
    rw [P.step i hi _ _ (agree_old u P.ask a b hab)]
  obs := by
    intro a b hab
    rw [P.obs _ _ (agree_old u P.ask a b hab)]

def Valid (N : ℕ) (I : Input n) := Healthy I.W ∧ guarded I.S ∧ I.S.card ≤ N

def Ready (n T K : ℕ) :=
  (∀ t ≤ T, ∀ W : Weights n, Healthy W → ∀ i, token T K t W i ∈ Set.Icc (0:ℝ) (1/8)) ∧
  ∀ {J N t : ℕ}, 0<J → t<T → ∀ I : Input n, Valid N I →
    ∀ w : Grid n J → ℝ, (∀ a,0 ≤ w a) → ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ stageCost n T K N) ∧
      E w (fun a => if Cert T t I a (P.out a) then loss (P.out a).W else 1) ≤
        (∑ a,w a)*(loss I.W+stageRisk n K)

theorem ready (h : Staged n T K) : Ready n T K := by
  refine ⟨h.1,?_⟩
  intro J N t hJ ht I hi w hw
  choose u mem using hi.2.1
  let p : Grid n J → ℝ := fun a => w (atGrid u a)
  obtain ⟨P,budget,risk⟩ := h.2 hJ ht _ (ok u I hi.1 mem hi.2.2) p (fun _ => hw _)
  refine ⟨plan u P,fun a => ?_,?_⟩
  · simp only [plan,bill]
    exact budget _
  let f (a : Grid n J) :=
    if Cert T t (moveI u I) a (P.out a) then loss (P.out a).W else 1
  have e : (∑ a,p a) = ∑ a,w a := Equiv.sum_comp (perm u) w
  have eq : E p f = E w (fun a => f (atGrid u a)) := by
    unfold E
    have eq := Equiv.sum_comp (perm u) (fun a => p a*f a)
    rw [←eq]
    exact sum_congr rfl fun a _ => by
      change w (atGrid u (atGrid u a)) * f (atGrid u a) = _
      rw [grid_twice]
  change E p f ≤ (∑ a,p a)*(loss (moveW u I.W)+stageRisk n K) at risk
  rw [e,eq,loss_move] at risk
  apply le_trans _ risk
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  change (if Cert T t I a (moveR u (P.out (atGrid u a))) then
      loss (moveW u (P.out (atGrid u a)).W) else 1) ≤ _
  rw [loss_move]
  simp only [f]
  split
  next hgood =>
    split
    · exact le_rfl
    · exact (loss_move u _).symm.le.trans hgood.2.1.2.le
  next hbad =>
    split
    next h => exact (hbad (cert u I a _ h)).elim
    next => exact le_rfl

#print axioms ready
end
end Review.Engine.Paired