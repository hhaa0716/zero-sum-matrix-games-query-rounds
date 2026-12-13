import T4Ghost

namespace Bandit
open Batch2 Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

variable {I : Type} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N]
def unif (I : Type) [Fintype I] (_ : I) := (Fintype.card I : ℝ)⁻¹
theorem pu (I : Type) [Fintype I] [Nonempty I] : Prob (unif I) := by
  refine ⟨fun i => by unfold unif;positivity,?_⟩
  simp [unif]
theorem sampler (N : ℕ) [NeZero N] {q : I → ℝ} (h : Prob q) :
    ∃ σ : Fin N → I, ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      E (unif (Fin N)) (fun i => f (σ i)) ≤ E q f + (Fintype.card I:ℝ)/N := by
  obtain ⟨m,tot,e⟩ := integer_weights h N (Nat.pos_of_ne_zero (NeZero.ne N))
  let J := Σ i, Fin (m i)
  have eq : Fintype.card (Fin N) = Fintype.card J := by simp [J,Fintype.card_sigma,tot]
  let a := Fintype.equivOfCardEq eq
  refine ⟨fun i => (a i).1,fun f lo hi => le_of_eq_of_le ?_ (e f lo hi)⟩
  have ee := Equiv.sum_comp a (fun j : J => (N:ℝ)⁻¹*f j.1)
  simp only [E,unif,Fintype.card_fin]
  rw [ee,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp [div_eq_mul_inv,mul_assoc]

def Tape (N : ℕ) : ℕ → Type
  | 0 => Unit
  | t+1 => Fin N × Tape N t

instance tf (N t : ℕ) : Fintype (Tape N t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih => exact inferInstanceAs (Fintype (Fin N × Tape N t))
instance tn (N t : ℕ) [NeZero N] : Nonempty (Tape N t) := by
  induction t with
  | zero => exact ⟨()⟩
  | succ t ih => exact ⟨(0,Classical.arbitrary (Tape N t))⟩

omit [NeZero N] in
theorem splitTape {t : ℕ} (f : Tape N (t+1) → ℝ) :
    E (unif (Tape N (t+1))) f =
    E (unif (Fin N)) (fun i => E (unif (Tape N t)) (fun w => f (i,w))) := by
  change E (unif (Fin N × Tape N t)) f = _
  have e : unif (Fin N × Tape N t) = tensor (unif (Fin N)) (unif (Tape N t)) := by
    funext a
    simp [unif,Fintype.card_prod,tensor,mul_comm]
  rw [e]
  exact prodE (unif (Fin N)) (unif (Tape N t)) f

abbrev Pair (n : ℕ) := Act n × Act n
structure Run (n : ℕ) where
  row : V n
  col : V n
  total : ℝ
def dice (s : Run n) := tensor (law s.row) (law s.col)
theorem pd (s : Run n) : Prob (dice s) := pt (pl _) (pl _)
def draw (N : ℕ) [NeZero N] (s : Run n) : Fin N → Pair n := (sampler N (pd s)).choose

def advance (A : Fin n → V n) (η : ℝ) (s : Run n) (a : Pair n) : Run n :=
  ⟨update η s.row a.1 (1 - A a.1.2 a.2.1),update η s.col a.2 (A a.1.1 a.2.2),
    s.total + A a.1.1 a.2.1⟩

def play (A : Fin n → V n) (η : ℝ) : ∀ t : ℕ, Tape N t → Run n → ℝ
  | 0, _, s => s.total
  | t+1, w, s => play A η t (Prod.snd w) (advance A η s (draw N s (Prod.fst w)))

#print axioms sampler
#print axioms splitTape
#print axioms pd
end
end Bandit

