import Q5Seed

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

abbrev Weights (n : ℕ) := Label n → ℝ
abbrev Team (n : ℕ) := Finset (Label n)

structure Input (n : ℕ) where
  W : Weights n
  S : Team n

structure Result (n K : ℕ) where
  f : Path n K
  z : ℝ
  W : Weights n

def time (s : ℝ) := ⌈64/s⌉₊
def length (n T : ℕ) := ⌈T*log (2*n:ℝ)⌉₊
def size (n T : ℕ) := 2048*length n T
def stageCost (n T K N : ℕ) : ℝ := 2048*(n:ℝ)*T + (N+1:ℝ)*K
def stageRisk (n K : ℕ) : ℝ := 3*(K:ℝ)/n^2
def loss (W : Weights n) := (∑ i, W i)/(n:ℝ)^4
def Healthy (W : Weights n) := (∀ i, 1 ≤ W i) ∧ loss W < 1
def token (T K t : ℕ) (W : Weights n) (i : Label n) :=
  log (W i) * (32*T:ℝ)/K + (t:ℝ)/(16*(T:ℝ))
def Ok [NeZero n] (N : ℕ) (I : Input n) :=
  Healthy I.W ∧ (∀ b, (b,0) ∈ I.S) ∧ I.S.card ≤ N

def Cert (T t : ℕ) (I : Input n) (a : Grid n J) (x : Result n K) :=
  x.z = center (board a) x.f ∧ Healthy x.W ∧
  (∀ i ∈ I.S, dev (board a) x.f i ≤ token T K (t+1) x.W i - token T K t I.W i) ∧
  ∀ j, (true,(x.f j).1) ∈ I.S ∧ (false,(x.f j).2) ∈ I.S

def Staged (n T K : ℕ) [NeZero n] :=
  (∀ t ≤ T, ∀ W : Weights n, Healthy W → ∀ i, token T K t W i ∈ Set.Icc (0:ℝ) (1/8)) ∧
  ∀ {J N t : ℕ}, 0<J → t<T → ∀ I : Input n, Ok N I →
    ∀ w : Grid n J → ℝ, (∀ a,0 ≤ w a) → ∃ P : Plan n J 4096 (Result n K),
      (∀ a,(paid P.ask a 4096:ℝ) ≤ stageCost n T K N) ∧
      E w (fun a => if Cert T t I a (P.out a) then loss (P.out a).W else 1) ≤
        (∑ a,w a)*(loss I.W+stageRisk n K)

def hot (T : ℕ) (A : Board n) (f : ℕ → Path n K) :=
  univ.filter fun i => ∃ r t : ℕ, r≤t ∧ t≤T ∧ 1/4 < ∑ j ∈ Ico r t, dev A (f j) i

def Cover (T K : ℕ) (H : ℝ) (A : Board n) (u : Team n) :=
  ∀ t₀ ≤ T, ∀ f : ℕ → Path n K,
    (∀ i ∈ u, ∀ r t : ℕ, r≤t → t≤t₀ → (∑ j ∈ Ico r t, dev A (f j) i) ≤ 1/8) →
    ((hot t₀ A f).card:ℝ) ≤ H

def Seeding (n T K : ℕ) [NeZero n] (m : ℕ) (H e : ℝ) :=
  ∀ J : ℕ, Can 0 0 e (fun (a : Grid n J) (u : Team n) =>
    (∀ b, (b,0) ∈ u) ∧ u.card ≤ m+2 ∧ Cover T K H (board a) u)

theorem healthy_nn {W : Weights n} (h : Healthy W) : 0 ≤ loss W :=
  div_nonneg (sum_nonneg fun i _ => zero_le_one.trans (h.1 i)) (by positivity)

#print axioms healthy_nn
end
end Review.Engine
