import NearBoardGame
import Relabel

/-! Append a public identity block to a private board, then duplicate
action zero as necessary. Only one private answer is ever needed to
answer one query to the larger board. -/
namespace Paper01.GapEndLowerBlock
open Finset HiddenPath NearModel ValueQueryModel PathCollision
noncomputable section

variable {n ℓ N : ℕ}

def plusId (ℓ : ℕ) (A : MatrixInput n) :
    Fin n ⊕ Fin ℓ → Fin n ⊕ Fin ℓ → ℚ
  | .inl i, .inl j => A i j
  | .inr i, .inr j => if i = j then 1 else 0
  | _, _ => 0

private def strat (ℓ : ℕ) (v : ℚ) (hv : 0 ≤ v) (x : Strategy (Fin n)) :
    Strategy (Fin n ⊕ Fin ℓ) where
  weight := Sum.elim (fun i => x.weight i / (1+ℓ*v)) (fun _ => v / (1+ℓ*v))
  nonneg a := by
    have hd : 0 ≤ 1+(ℓ:ℚ)*v := by positivity
    cases a with
    | inl i => exact div_nonneg (x.nonneg i) hd
    | inr i => exact div_nonneg hv hd
  total := by
    have hd : 0 < 1+(ℓ:ℚ)*v := by positivity
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_div, x.total, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem plusId_hasValue (ℓ : ℕ) {A : MatrixInput n} {v : ℚ} (hv : 0 ≤ v)
    (cert : HasValue A v) : HasValue (plusId ℓ A) (v / (1+ℓ*v)) := by
  obtain ⟨x,y,hx,hy⟩ := cert
  have hd : 0 ≤ 1+(ℓ:ℚ)*v := by positivity
  refine ⟨strat ℓ v hv x,strat ℓ v hv y,?_,?_⟩
  · rintro (j|j)
    · simpa [payoff,strat,plusId,Fintype.sum_sum_type,div_mul_eq_mul_div,
        ← Finset.sum_div] using div_le_div_of_nonneg_right (hx j) hd
    · simp [payoff,strat,plusId,Fintype.sum_sum_type,mul_ite]
  · rintro (i|i)
    · simpa [payoff,strat,plusId,Fintype.sum_sum_type,div_mul_eq_mul_div,
        ← Finset.sum_div] using div_le_div_of_nonneg_right (hy i) hd
    · simp [payoff,strat,plusId,Fintype.sum_sum_type,mul_ite]

variable [NeZero n]

def label (_h : n+ℓ ≤ N) (i : Fin N) : Fin n ⊕ Fin ℓ :=
  if hi : i.val < n+ℓ then finSumFinEquiv.symm ⟨i.val,hi⟩ else .inl 0

theorem label_surj (h : n+ℓ ≤ N) : Function.Surjective (label h) := by
  intro z
  let j : Fin (n+ℓ) := finSumFinEquiv z
  refine ⟨⟨j.val,j.isLt.trans_le h⟩,?_⟩
  simp [label,j.isLt,j]

def big (h : n+ℓ ≤ N) (A : MatrixInput n) : MatrixInput N :=
  fun i j => plusId ℓ A (label h i) (label h j)

theorem big_binary (h : n+ℓ ≤ N) {A : MatrixInput n} (hA : Binary A) :
    Binary (big h A) := by
  intro i j
  unfold big
  cases hi : label h i with
  | inl a =>
    cases hj : label h j with
    | inl b => exact hA a b
    | inr _ => simp [plusId]
  | inr a =>
    cases hj : label h j with
    | inl b => simp [plusId]
    | inr b => by_cases eq : a=b <;> simp [plusId,eq]

theorem big_hasValue (h : n+ℓ ≤ N) {A : MatrixInput n} {v : ℚ} (hv : 0 ≤ v)
    (cert : HasValue A v) : HasValue (big h A) (v / (1+ℓ*v)) :=
  HiddenPathRelabel.hasValue_pullback (plusId_hasValue ℓ hv cert) (label_surj h) (label_surj h)

theorem big_value [NeZero N] (h : n+ℓ ≤ N) {A : MatrixInput n} {v : ℚ} (hv : 0 ≤ v)
    (cert : HasValue A v) :
    Upper.IntervalSolver.gameValue (fun i j => (big h A i j : ℝ)) = (v:ℝ)/(1+(ℓ:ℝ)*v) := by
  simpa using Upper.OutputMatch.certified_value (big_hasValue h hv cert)

theorem hidden_value [NeZero N] {r : ℕ} {s : ℕ → ℕ} (h : n+ℓ ≤ N)
    (ht : NearBoards.Thresholds n r s) (row col : Equiv.Perm (Fin n)) (bit : Bool) :
    Upper.IntervalSolver.gameValue
      (fun i j => (big h (NearBoards.board r s row col bit) i j : ℝ)) =
      if bit then 1/((r:ℝ)+ℓ) else 0 := by
  cases bit with
  | false => simpa using big_value h (le_refl (0:ℚ)) (NearBoards.weak_value ht row col)
  | true =>
    have hr : 0 < (r:ℝ) := by exact_mod_cast ht.positive
    have he : (1/(r:ℝ))/(1+ℓ*(1/r)) = 1/(r+ℓ) := by
      have hsum : 0 < (r:ℝ)+ℓ := by positivity
      have hden : 0 < 1+ℓ*(1/(r:ℝ)) := by positivity
      field_simp
    change _ = 1/((r:ℝ)+ℓ)
    apply Eq.trans _ he
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
      big_value h (by positivity : 0 ≤ 1/(r:ℚ)) (NearBoards.strong_value ht row col)

def addr (h : n+ℓ ≤ N) (p : Cell N) : Cell n :=
  match label h p.1, label h p.2 with
  | .inl i, .inl j => (i,j)
  | _,_ => (0,0)

def mask (h : n+ℓ ≤ N) (p : Cell N) (v : ℚ) : ℚ :=
  match label h p.1, label h p.2 with
  | .inl _, .inl _ => v
  | .inr i, .inr j => if i=j then 1 else 0
  | _, _ => 0

theorem big_oracle (h : n+ℓ ≤ N) (A : MatrixInput n) (p : Cell N) :
    mask h p (A (addr h p).1 (addr h p).2) = big h A p.1 p.2 := by
  unfold mask addr big
  cases label h p.1 <;> cases label h p.2 <;> rfl

#print axioms big_value
#print axioms hidden_value
#print axioms big_oracle
end
end Paper01.GapEndLowerBlock
