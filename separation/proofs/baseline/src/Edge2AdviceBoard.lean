import Edge2AdvicePush
import Edge2Game

namespace Edge2.Advice
open Finset Paper01 Paper01.Adaptive Paper01.PathCollision
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.FirstReadNormalForm
noncomputable section

variable {n m N K : ℕ} {G I J : Type} [DecidableEq G]

/-- A fixed partition and fixed public rows, independent of the hidden board. -/
structure Public (n K : ℕ) where
  row : Fin K → Fin n
  cls : Fin n → Fin K
def Promised (p : Public n K) (A : MatrixInput n) :=
  NearModel.Binary A ∧
  (∀ c j, RealBoard A (p.row c) j = flag (p.cls j = c)) ∧
  gameValue (RealBoard A) = 1/(K:ℝ)

structure Blocks (p : Public n K) (G I J : Type) where
  group : Fin K → G
  rows : Fin n → Fin K ⊕ G × I
  cols : Fin n → J
  full : Function.Surjective (fun j => (p.cls j,cols j))
  pre : ∀ c, rows (p.row c) = .inl c
  available : Function.Surjective rows

structure CellMap (m N : ℕ) (I J : Type) where
  addr : I → J → Fin m × Fin N
  mask : I → J → Bool → Bool

variable {p : Public n K} (b : Blocks p G I J) (f : CellMap m N I J)
def val (B : Board m N) (i : I) (j : J) :=
  bit (f.mask i j (B (f.addr i j).1 (f.addr i j).2))
def read [NeZero m] [NeZero N] (z : Cell n) : Fin m × Fin N :=
  match b.rows z.1 with
  | .inl _ => (0,0)
  | .inr a => f.addr a.2 (b.cols z.2)
def bitQ (v : Bool) : ℚ := if v then 1 else 0
def decode (z : Cell n) (v : Bool) : ℚ :=
  match b.rows z.1 with
  | .inl c => if p.cls z.2 = c then 1 else 0
  | .inr a => if b.group (p.cls z.2) = a.1 then bitQ (f.mask a.2 (b.cols z.2) v) else 0
variable [NeZero m] [NeZero N]
def game (B : Board m N) : MatrixInput n :=
  fun i j => oracle (read b f) (decode b f) B (i,j)
theorem binary (B : Board m N) : NearModel.Binary (game b f B) := by
  intro i j
  unfold game oracle decode bitQ
  dsimp only
  split
  · split <;> simp
  · split <;> simp
theorem pub {i : Fin n} {c : Fin K} (e : b.rows i = .inl c) (B : Board m N) (j : Fin n) :
    RealBoard (game b f B) i j = flag (p.cls j = c) := by
  by_cases h : p.cls j = c <;> simp [RealBoard,game,oracle,decode,e,h,flag]
theorem hidden {i : Fin n} {g : G} {a : I} (e : b.rows i = .inr (g,a))
    (B : Board m N) (j : Fin n) :
    RealBoard (game b f B) i j =
      flag (b.group (p.cls j) = g) * val f B a (b.cols j) := by
  by_cases h : b.group (p.cls j) = g <;>
    simp [RealBoard,game,oracle,decode,read,bitQ,val,bit,e,h,flag]
  split <;> simp
theorem lowerHalf (hK : 0 < K) (B : Board m N) :
    lower (RealBoard (game b f B))
      (⟨send p.row (avg K),sendDist _ (avgDist hK)⟩ : Mix (Fin n)) (1/(K:ℝ)) := by
  intro j
  change _ ≤ E (send p.row (avg K)) (fun i => RealBoard (game b f B) i j)
  rw [sendE]
  simp only [fun c => pub b f (b.pre c) B j,avg,E,← mul_sum,uniqueFlag',mul_one,le_refl]

theorem decoded [Fintype G] [Fintype J] (B : Board m N) {s : ℝ} {y : Mix (Fin n)}
    (win : Secure s (game b f B) y) (prom : Promised p (game b f B)) (a : I) :
    E (send b.cols y.val) (val f B a) ≤ (Fintype.card G:ℝ)*(1/K+s) := by
  let Z (g : G) (j : Fin n) :=
    flag (b.group (p.cls j) = g) * val f B a (b.cols j)
  have h (g : G) : E y.val (Z g) ≤ 1/(K:ℝ)+s := by
    obtain ⟨i,hi⟩ := b.available (.inr (g,a))
    have x := win i
    change E y.val (RealBoard (game b f B) i) ≤ _ at x
    rw [prom.2.2] at x
    exact (E_congr _ (hidden b f hi B)).symm.le.trans x
  have all := sum_le_sum (s:=univ) (fun g _ => h g)
  rw [sendE]
  simp only [E,Z,sum_const,card_univ,nsmul_eq_mul] at all
  rw [sum_comm] at all
  simp only [← mul_sum,← sum_mul,uniqueFlag',one_mul] at all
  exact all

#print axioms decoded
#print axioms lowerHalf
end
end Edge2.Advice