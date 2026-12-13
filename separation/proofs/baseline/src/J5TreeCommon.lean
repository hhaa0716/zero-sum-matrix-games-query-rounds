import J5TreeRisk
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Bandit
variable [NeZero n]

abbrev Tickets (J T K N : ℕ) (u : Team n) := {g : World n J T K → Bool //
  ∃ F, Tree N 0 T (start K u) F ∧ ∀ a, g a = decide (Sound N T u a (F a))}

def machine {u : Team n} (g : Tickets J T K N u) := g.property.choose

def risk (n T K : ℕ) := 2*(n:ℝ)/n^4+T*stageRisk n K

theorem initial (u : Team n) (K : ℕ) :
    loss (start K u).I.W = 2*(n:ℝ)/n^4 := by
  simp [loss,start,Label]

noncomputable instance ticketType {u : Team n} : Fintype (Tickets J T K N u) := by
  unfold Tickets
  exact Fintype.ofFinite _

theorem common (h : Actor n T K) (hJ : 0<J) (hn : 2≤(n:ℝ))
    (N : ℕ) {u : Team n} (gu : guarded u) :
    ∃ p : Tickets J T K N u → ℝ, Prob p ∧
      ∀ a, E p (fun g => mark (¬Sound N T u a (machine g a))) ≤ risk n T K := by
  have g0 : Healthy (start K u).I.W := by
    refine ⟨fun _ => le_rfl,?_⟩
    rw [initial,div_lt_one (by positivity),show (n:ℝ)^4 = n^3*n by ring]
    exact mul_lt_mul_of_pos_right (by nlinarith [show (2:ℝ)^3 ≤ (n:ℝ)^3 from pow_le_pow_left₀ (by norm_num) hn 3]) (by positivity)
  let D := Tickets J T K N u
  let enc := fun F (p : Tree N 0 T (start K u) F) =>
    (⟨fun a => decide (Sound N T u a (F a)),F,p,fun _ => rfl⟩ : D)
  have ex : Nonempty D := by
    obtain ⟨F,t,_⟩ := run (N:=N) (u:=u) h hJ (Nat.zero_add T) (start K u)
      (fun _ => 0) (fun _ => le_rfl)
    exact ⟨enc F t⟩
  apply remove_prior (fun a (g : D) => mark (¬ Sound N T u a (machine g a)))
  intro w hw
  obtain ⟨F,t,b⟩ := run (N:=N) (u:=u) h hJ (Nat.zero_add T) (start K u) w hw.1
  have ok (a : World n J T K) : Sound N 0 u a (start K u) :=
    ⟨.init gu g0,le_rfl,fun _ => rfl⟩
  have ini (a : World n J T K) : debt N 0 u a (start K u) = 2*(n:ℝ)/n^4 := by
    rw [debt,if_pos (ok a),initial]
  simp only [ini,E_const hw] at b
  let g := enc F t
  refine ⟨_,single_mem_stdSimplex ℝ g, le_trans ?_ b⟩
  apply E_mono hw
  intro a
  have r : Sound N T u a (machine g a) ↔ Sound N T u a (F a) :=
    decide_eq_decide.mp (g.property.choose_spec.2 a).symm
  unfold E
  rw [sum_eq_single g]
  · simp only [Pi.single_eq_same,one_mul,mark,r]
    split
    next no => rw [debt,if_neg no]
    next => exact debt_ge
  · intro z _ ne;rw [Pi.single_eq_of_ne ne,zero_mul]
  · simp

#print axioms common
end
end Review.Engine.Paired