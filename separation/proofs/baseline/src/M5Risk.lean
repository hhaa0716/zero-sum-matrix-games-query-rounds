import M5Valid
import M5Bound

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}


structure Policy (n J K : ℕ) where
  batches : ℕ
  budget : ℝ
  nn : 0 ≤ budget
  more : ℕ → Page n K → Result n K → (Label n → ℝ) → Plan n J batches (Team n)
  cap : ∀ t x y z a, (paid (more t x y z).ask a batches:ℝ) ≤ budget

def none (n J K : ℕ) : Policy n J K :=
  ⟨0,0,le_rfl,fun _ _ _ _ => Plan.pure ∅,by simp [paid]⟩

inductive Legal [NeZero n] (P : Policy n J K) (T N : ℕ) (D u : Team n) (a : Grid n J) :
    ℕ → Page n K → Prop
| first : Legal P T N D u a 0 (fresh u K)
| go {j : ℕ} {v : Page n K} (old : Legal P T N D u a j v)
    (fit : v.I.S.card ≤ N) (y : Result n K) (z : Label n → ℝ) (h : Cert T j v.I a y) :
    Legal P T N D u a (j+1) (append D j v y z ((P.more j v y z).out a))

variable [NeZero n] {P : Policy n J K} {D u : Team n} {a : Grid n J} {x : Page n K}
theorem Legal.alone (h : Legal (none n J K) T N D u a t x) :
    x.I.S ⊆ u ∪ tagged D x := by
  induction h with
  | first => exact fun _ h => mem_union_left _ h
  | @go j v old fit y z c ih =>
    intro i hi
    rcases mem_union.mp hi with b|e
    · rcases mem_union.mp b with b|k
      · rcases mem_union.mp (ih b) with b|k
        · exact mem_union_left _ b
        obtain ⟨m,r⟩ := mem_filter.mp k
        exact mem_union_right _ (mem_filter.mpr ⟨m,by simp only [append,add,if_pos r];exact r⟩)
      · exact mem_union_right _ k
    · exact False.elim (notMem_empty i e)

structure Pass (P : Policy n J K) (T N : ℕ) (W H : ℝ) (D u : Team n)
    (t : ℕ) (a : Grid n J) (x : Page n K) : Prop where
  path : Legal P T N D u a t x
  hist : History T t H D u (board a) x
  low : fee W H T t D (board a) x < 1

def debt (P : Policy n J K) (T N : ℕ) (W H : ℝ) (D u : Team n)
    (t : ℕ) (a : Grid n J) (x : Page n K) :=
  if Pass P T N W H D u t a x then min 1 (Engine.loss x.I.W+fee W H T t D (board a) x)
  else 1

def pause (P : Policy n J K) (T N : ℕ) (W H : ℝ) (D u : Team n)
    (t : ℕ) (x : Page n K) (a : Grid n J) (y : Result n K) :=
  if Pass P T N W H D u t a x ∧ Cert T t x.I a y then
    min 1 (Engine.loss y.W+fee W H T t D (board a) x) else 1

theorem debt_le : debt P T N W H D u t a x ≤ 1 := by unfold debt;split <;> simp
theorem pause_le (y : Result n K) : pause P T N W H D u t x a y ≤ 1 := by unfold pause;split <;> simp

theorem play_engine (P : Policy n J K) (W H : ℝ) (D u : Team n)
    (hw : 1<W) (hh : 0<H) (ht : t<T) (hJ : 0<J)
    (op : Staged n T K) (x : Page n K) (hx : Ok N x.I) :
    RunAt 4096 (stageCost n T K N)
      (fun a => debt P T N W H D u t a x + stageRisk n K)
      (pause P T N W H D u t x) := by
  intro w nn
  let f := fun a => debt P T N W H D u t a x
  let v (a) := if f a < 1 then w a else 0
  obtain ⟨R,cap,c⟩ := op.2 hJ ht x.I hx v (fun a => ite_nonneg (nn a) le_rfl)
  let p := fun a => if Cert T t x.I a (R.out a) then Engine.loss (R.out a).W else 1
  let b := Engine.loss x.I.W+stageRisk n K
  have e : E v (fun a => p a-b) ≤ 0 := by
    rw [E_sub];unfold E;rw [←sum_mul]
    exact sub_nonpos.mpr c
  refine ⟨R,cap,sub_nonpos.mp ?_⟩
  rw [←E_sub]
  apply le_trans _ e
  apply sum_le_sum
  intro a _
  unfold v
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (nn a)
    unfold f debt at h
    split at h
    · rename_i g
      have s := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
      simp only [p,b,pause,debt,if_pos g,min_eq_right s.le]
      by_cases v0 : Cert T t x.I a (R.out a) <;> simp only [v0,g,and_true,and_false,if_true,if_false]
      · linarith only [min_le_right (1:ℝ) (Engine.loss (R.out a).W+fee W H T t D (board a) x)]
      · unfold fee
        linarith only [energy_nn (by linarith : 0<W) hh (samples W T) t D (x.v (board a))]
    · exact (lt_irrefl _ h).elim
  · rename_i h
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (nn a) (sub_nonpos.mpr
      ((pause_le _).trans ((le_of_not_gt h).trans (le_add_of_nonneg_right (by
        unfold stageRisk;positivity)))))

#print axioms play_engine
#print axioms Legal.alone
end
end Review.Scan
