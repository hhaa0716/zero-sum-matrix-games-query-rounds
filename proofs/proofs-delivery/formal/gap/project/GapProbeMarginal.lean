import GapExecDraw
import GapExecMarginal
import GapRadBoth
import GapThresholdCoverTree

/-! Conditional cover probabilities for the actual four-array first
batch. Each layer tests slots of either array; different layer tests
may share slots. The full opposite-side arrays stay fixed in a test. -/
namespace Paper01.GapProbeMarginal
open Finset Upper.IntervalSolver BinaryReduction.FrontTwoBatch GapThresholdCoverTree
open SamplingHit (drawWeight drawWeight_total)
open scoped Classical
noncomputable section
variable {n d l k : ℕ}

abbrev Side (n d l : ℕ) := (Fin d → Fin n) × (Fin l → Fin n)
def rows (p : Probe n d l) : Side n d l := (p.smallRows,p.largeRows)
def cols (p : Probe n d l) : Side n d l := (p.smallCols,p.largeCols)

def split : Probe n d l ≃ Side n d l × Side n d l :=
  ⟨fun p => (rows p,cols p), fun z => ⟨z.1.1,z.2.1,z.1.2,z.2.2⟩,
   fun _ => rfl,fun _ => rfl⟩

inductive Pick (d l k : ℕ)
  | small (e : Fin k ↪ Fin d)
  | large (e : Fin k ↪ Fin l)

def get (pick : Pick d l k) (a : Side n d l) : Fin k → Fin n :=
  match pick with
  | .small e => fun j => a.1 (e j)
  | .large e => fun j => a.2 (e j)

def sw (p : Mix (Fin n)) (a : Side n d l) :=
  drawWeight p.val a.1 * drawWeight p.val a.2

theorem sw_nonneg (p : Mix (Fin n)) (a : Side n d l) : 0≤sw p a :=
  mul_nonneg (prod_nonneg fun i _ => p.property.1 (a.1 i))
    (prod_nonneg fun i _ => p.property.1 (a.2 i))

theorem sw_sum (p : Mix (Fin n)) : (∑ a : Side n d l, sw p a) = 1 := by
  simp only [Fintype.sum_prod_type,sw, ←mul_sum,drawWeight_total _ p.property.2,
    mul_one]

theorem extracted (p : Mix (Fin n)) (pick : Pick d l k)
    (F : (Fin k → Fin n) → ℝ) :
    (∑ a : Side n d l, sw p a * F (get pick a)) =
      ∑ z, drawWeight p.val z * F z := by
  cases pick with
  | small e =>
    rw [←GapExecMarginal.subtuple p.val p.property.2 e F]
    simp only [Fintype.sum_prod_type,sw,get]
    apply sum_congr rfl
    intro a _
    simp only [mul_right_comm (drawWeight p.val a) _ (F _),←mul_sum,
      drawWeight_total _ p.property.2, mul_one]
  | large e =>
    rw [←GapExecMarginal.subtuple p.val p.property.2 e F]
    simp only [Fintype.sum_prod_type,sw,get, mul_assoc, ←mul_sum, ←sum_mul,
      drawWeight_total _ p.property.2, one_mul]

theorem miss_filter {J : Type*} [Fintype J] (w : J → ℝ) (P : J → Prop) :
    (∑ j, w j * miss (P j)) = ∑ j ∈ univ.filter (fun j => ¬ P j), w j := by
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : P j <;> simp [miss,h]

variable {H : Type*} [Fintype H] {ns : H → ℕ}

def covers (picks : ∀ h, Pick d l (ns h))
    (okR okC : ∀ h,(Fin (ns h) → Fin n) → Side n d l → Prop) (p : Probe n d l) : Prop :=
  ∀ h, okR h (get (picks h) (rows p)) (cols p) ∧ okC h (get (picks h) (cols p)) (rows p)

theorem one_step [NeZero n] (x y : Mix (Fin n)) (picks : ∀ h, Pick d l (ns h))
    (okR okC : ∀ h,(Fin (ns h) → Fin n) → Side n d l → Prop)
    (eR eC : H → ℝ)
    (hr : ∀ h o, (∑ v : Fin (ns h) → Fin n, drawWeight x.val v * miss (okR h v o)) ≤ eR h)
    (hc : ∀ h o, (∑ v : Fin (ns h) → Fin n, drawWeight y.val v * miss (okC h v o)) ≤ eC h) :
    (∑ p : Probe n d l, GapExecDraw.probeWeight x y p * miss (covers picks okR okC p)) ≤
      ∑ h, (eR h + eC h) := by
  classical
  let br h (a b : Side n d l) := ¬okR h (get (picks h) a) b
  let bc h (a b : Side n d l) := ¬okC h (get (picks h) b) a
  have r h b : (∑ a ∈ univ.filter (fun a => br h a b), sw x a) ≤ eR h := by
    dsimp only [br]
    rw [←miss_filter]
    exact (extracted x (picks h) (fun v => miss (okR h v b))).le.trans (hr h b)
  have c h a : (∑ b ∈ univ.filter (fun b => bc h a b), sw y b) ≤ eC h := by
    dsimp only [bc]
    rw [←miss_filter]
    exact (extracted y (picks h) (fun v => miss (okC h v a))).le.trans (hc h a)
  have U := GapRad.conditional_layer_union (sw x) (sw y) (sw_nonneg x) (sw_nonneg y)
    (sw_sum x) (sw_sum y) br bc eR eC
    (fun h b => by convert! r h b using 1; congr! 3)
    (fun h a => by convert! c h a using 1; congr! 3)
  apply le_trans _ U
  apply le_of_eq
  rw [sum_filter]
  apply Fintype.sum_equiv split
  intro p
  have no : (∃ h, br h (split p).1 (split p).2 ∨ bc h (split p).1 (split p).2) ↔
      ¬covers picks okR okC p := by
    change (∃ h, ¬okR h (get (picks h) (rows p)) (cols p) ∨
      ¬okC h (get (picks h) (cols p)) (rows p)) ↔ ¬covers picks okR okC p
    simp only [covers,not_forall,not_and_or]
  by_cases hp : covers picks okR okC p
  · rw [if_neg (fun w => no.mp w hp)]
    simp [miss,hp]
  · rw [if_pos (no.mpr hp)]
    simp only [hp, miss, if_false, mul_one]
    rfl

#print axioms one_step
end
end Paper01.GapProbeMarginal
