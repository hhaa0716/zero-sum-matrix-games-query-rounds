import M5Ladder
import Z3Play

namespace Review.Stair
open Paper01.Upper.IntervalSolver Batch2 Thin Finset Real BinaryReduction.FrontTwoBatch
open Edge2.Coarse.Stair (logN diverges)
open scoped Classical
noncomputable section
variable {n J m k r t : ℕ} {q z δ e C d : ℝ}

def right (n : ℕ) (h : 0 < J) : Face n J :=
  ⟨fun a => realGame (board a),id,fun a i j => cell_bound a h (i,j),
    fun _ _ _ _ g => congrArg (fun q : ℚ => (q:ℝ)) g⟩

def left (n : ℕ) (h : 0 < J) : Face n J :=
  ⟨fun a i j => 1-realGame (board a) j i,Prod.swap,
    fun a i j => by
      have g : realGame (board a) j i ∈ Set.Icc (0:ℝ) 1 := cell_bound a h (j,i)
      exact ⟨sub_nonneg.mpr g.2,sub_le_self _ g.1⟩,
    fun _ _ _ _ g => congrArg (fun q : ℚ => 1-(q:ℝ)) g⟩

theorem flip_pay (h : 0 < J) (a : Grid n J) (p : Vec n) (j : Fin n) :
    mean p ((left n h).A a j) = 1-mean p (fun i => realGame (board a) i j) := by
  change E p.val (fun i => 1-realGame (board a) i j) = _
  rw [E_sub,E_const p.property]
  rfl

def H (δ : ℝ) (S : SetN n) (a : Grid n J) (x : Answer n) :=
  Hybrid δ S S (realGame (board a)) x

structure Use (δ : ℝ) (F : Face n J) (field : Answer n → Vec n) (b : Answer n → ℝ) : Prop where
  few : ∀ a x, H δ ∅ a x →
    ((leftOver univ (field x) (F.A a) (b x+δ)).card:ℝ) ≤ (n:ℝ)^(0.8:ℝ)
  good : ∀ S a x y, H δ ∅ a x → H δ S a y → Safe F S (field y) (b x+δ+2*δ) a

theorem rightGood (n : ℕ) (h : 0<J) (δ : ℝ) :
    Use δ (right n h) (fun x => x.col) (fun x => x.lo) where
  few _ _ g := g.2.2.2.1
  good S a x y hx hy i hi := by
    change mean y.col (realGame (board a) i) ≤ x.lo+δ+2*δ
    linarith [(abs_le.mp hx.1).1,(abs_le.mp hy.1).2,hy.2.1 i hi]

theorem leftGood (n : ℕ) (h : 0<J) (δ : ℝ) :
    Use δ (left n h) (fun x => x.row) (fun x => 1-x.lo) where
  few a x f := by
    apply le_trans _ f.2.2.2.2
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    have e := (mem_filter.mp hj).2
    rw [flip_pay] at e
    exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
  good S a x y hx hy j hj := by
    rw [flip_pay]
    linarith [(abs_le.mp hx.1).2,(abs_le.mp hy.1).1,hy.2.2.1 j hj]

def Offers (n J k r : ℕ) (q e δ : ℝ) :=
  ∀ S : SetN n, (k=0 ∨ narrow n 0 S) →
    Can r q e (fun (a : Grid n J) (y : Answer n) => H δ S a y)

def part (k : ℕ) (F : Face n J) (x : Answer n) (δ z : ℝ) (a : Grid n J) (p : Vec n) :=
  H δ ∅ a x → ∀ i, (k+1:ℝ)*mean p (F.A a i) ≤ k+(z+δ)+2*δ

theorem side [NeZero n] (x : Answer n) {F : Face n J} {field : Answer n → Vec n}
    {b : Answer n → ℝ} (u : Use δ F field b) (op : Offers n J k r q e δ)
    (hq : 0 ≤ q) (hc : 1 ≤ logN (k+2) n) (he : 0 < e) (hd : 0 < δ)
    (hs : Stages n k (2*δ) e) :
    Can (k+r) (budget n k (2*δ) (logN (k+2) n) q) ((k+1:ℝ)*e) (part k F x δ (b x)) := by
  have done (S : SetN n) (h : k=0 ∨ narrow n 0 S) :
      Can r q e (fun a y => H δ ∅ a x → Safe F S y (b x+δ+2*δ) a) := by
    apply (op S h).map field
    exact fun a y g f => u.good S a x y f g
  have v := ladder F (field x) (b x+δ) (fun a => H δ ∅ a x) (fun a => u.few a x)
    (k=0) done hq hc he (by positivity) k hs univ (fun h => Or.inl h) (fun _ => by simp)
  exact v.mono le_rfl le_rfl fun _ _ g h i => g h i (mem_univ _)

#print axioms side
#print axioms rightGood
#print axioms leftGood
end
end Review.Stair
