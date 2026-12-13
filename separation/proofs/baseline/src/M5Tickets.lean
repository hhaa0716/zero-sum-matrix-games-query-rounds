import M5Seven
namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

namespace OpenRule
open Bandit
variable [NeZero n]

abbrev Model (n T K : ℕ) := Plan n T 4096 (Result n K)

def risk (t : ℕ) (I : Input n) (P : Model n T K) (a : Grid n T) : ℝ :=
  if Cert T t I a (P.out a) then Engine.loss (P.out a).W else 1

omit [NeZero n] in
theorem risks (t : ℕ) (I : Input n) (P : Model n T K) (a : Grid n T) :
    risk t I P a ∈ Set.Icc (0:ℝ) 1 := by
  unfold risk
  split
  next h => exact ⟨healthy_nn h.2.1,h.2.1.2.le⟩
  next => exact ⟨zero_le_one,le_rfl⟩

def cost (P : Model n T K) (N : ℕ) :=
  ∀ a,(paid P.ask a 4096:ℝ) ≤ Engine.stageCost n T K (2*N)

def code (t : ℕ) (I : Input n) (P : Model n T K) (a : Grid n T) : Fin (n+1) :=
  ⟨⌊n*risk t I P a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_left (risks t I P a).2 (Nat.cast_nonneg (α:=ℝ) n)))⟩

abbrev Ticket (T K t N : ℕ) (I : Input n) := {g : Grid n T → Fin (n+1) //
  ∃ P : Model n T K, cost P N ∧ code t I P = g}

def tool {I : Input n} (g : Ticket T K t N I) := g.property.choose

theorem common (h : Staged n T K) (ht : t<T) {I : Input n} (hi : Ok (2*N) I) :
    ∃ μ : Ticket T K t N I → ℝ, Prob μ ∧
      ∀ a, E μ (fun g => risk t I (tool g) a) ≤
        Engine.loss I.W + stageRisk n K + 1/n := by
  have tp := Nat.zero_lt_of_lt ht
  let L := Ticket T K t N I
  let enc := fun P (hc : cost (T:=T) (K:=K) P N) => (⟨_,P,hc,rfl⟩ : L)
  have ne : Nonempty L := by
    obtain ⟨P,hP,_⟩ := h.2 tp ht I hi (fun _ => 0) (fun _ => le_rfl)
    exact ⟨enc P hP⟩
  apply remove_prior (fun a (g : L) => risk t I (tool g) a)
  intro w hw
  obtain ⟨P,cap,b⟩ := h.2 tp ht I hi w hw.1
  rw [hw.2,one_mul] at b
  let g := enc P cap
  refine ⟨_,single_mem_stdSimplex ℝ g,?_⟩
  have y : E w (fun a => risk t I P a + 1/n) ≤
      Engine.loss I.W + stageRisk n K + 1/n := by
    rw [E_add,E_const hw]
    exact add_le_add b le_rfl
  apply le_trans _ y
  apply E_mono hw
  intro a
  unfold E
  rw [sum_eq_single g]
  · rw [Pi.single_eq_same,one_mul]
    have v : ⌊n*risk t I (tool g) a⌋₊ = ⌊n*risk t I P a⌋₊ :=
      congrArg Fin.val (congrFun g.property.choose_spec.2 a)
    have x := Nat.lt_floor_add_one (n*risk t I (tool g) a)
    rw [v] at x
    have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (risks t I P a).1)
    have np : 0<(n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    field_simp
    linarith
  · intro u _ ne;rw [Pi.single_eq_of_ne ne,zero_mul]
  · simp

#print axioms common
end OpenRule
end
end Review.Scan

