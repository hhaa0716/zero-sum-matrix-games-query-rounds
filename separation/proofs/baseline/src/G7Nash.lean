import C5Stop

namespace Complexity
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Filter Real RangeProof
noncomputable section
universe u
variable {n : ℕ} [NeZero n] {D : InputClass} {s Q : ℝ} {t : BinaryReduction.WholeWindow.Task}

open Finset Batch2
abbrev Actions (n : ℕ) := Mix (Fin n) × Mix (Fin n)
abbrev Bi (n : ℕ) := Cell n → ℚ × ℚ
abbrev Report (n : ℕ) := Transcript (Cell n) (ℚ × ℚ)
def bounded (A : Bi n) := ∀ c, (A c).1 ∈ Set.Icc (0:ℚ) 1 ∧ (A c).2 ∈ Set.Icc (0:ℚ) 1
def rowU (A : Bi n) (p : Actions n) (i : Fin n) := E p.2.val (fun j => ((A (i,j)).1:ℝ))
def colU (A : Bi n) (p : Actions n) (j : Fin n) := E p.1.val (fun i => ((A (i,j)).2:ℝ))
def Nash (A : Bi n) (s : ℝ) (p : Actions n) :=
  (∀ i, rowU A p i ≤ E p.1.val (rowU A p) + s) ∧
  (∀ j, colU A p j ≤ E p.2.val (colU A p) + s)

def liftA (A : MatrixInput n) : Bi n := fun c => (A c.1 c.2,1-A c.1 c.2)
omit [NeZero n] in
theorem liftOk {A : MatrixInput n} (h : NearModel.Binary A) : bounded (liftA A) := by
  intro c
  rcases h c.1 c.2 with e|e <;> simp [liftA,e]

theorem sumGap (A : MatrixInput n) (p : Actions n) (h : Nash (liftA A) s p) :
    fullGap (Edge2.RealBoard A) p.1 p.2 ≤ 2*s := by
  let C := fun j => E p.1.val (fun i => Edge2.RealBoard A i j)
  let w := E p.2.val C
  have q : E p.1.val (rowU (liftA A) p) = w := mean_swap (Edge2.RealBoard A) p.1 p.2
  have eq : colU (liftA A) p = fun j => 1-C j := by
    funext j
    simp only [colU,liftA,Rat.cast_sub,Rat.cast_one,E_sub,E_const p.1.property]
    rfl
  have b1 : univ.sup' univ_nonempty (fun i => mean p.2 (Edge2.RealBoard A i)) ≤ w+s := by
    exact sup'_le _ _ (fun i _ => (h.1 i).trans (add_le_add q.le le_rfl))
  have b2 : w-s ≤ univ.inf' univ_nonempty C := by
    apply le_inf'
    intro j _
    have hj := h.2 j
    rw [eq,E_sub,E_const p.2.property] at hj
    change 1-C j ≤ 1-w+s at hj
    linarith
  change _ - univ.inf' univ_nonempty C ≤ 2*s
  exact (sub_le_sub b1 b2).trans (by linarith)

def pairUp (c : Cell n × ℚ) := (c.1,c.2,1-c.2)
def enrich (h : Transcript (Cell n) ℚ) : Report n := h.map (List.map pairUp)

omit [NeZero n] in
theorem costSame (h : Transcript (Cell n) ℚ) : addresses (enrich h) = addresses h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    change addresses (enrich h) ∪ ((a.map pairUp).map Prod.fst).toFinset = _
    rw [ih,List.map_map]
    rfl

def simulated (a : Rule (Cell n) (ℚ × ℚ)) : Rule (Cell n) ℚ := fun k h => a k (enrich h)
omit [NeZero n] in
theorem answers (a : Rule (Cell n) (ℚ × ℚ)) (A : MatrixInput n) (k : ℕ) :
    enrich (Adaptive.run (simulated a) (fun _ c => A c.1 c.2) k) =
    Adaptive.run a (fun _ => liftA A) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Adaptive.run,Adaptive.run,← ih]
    simp only [enrich,List.map_cons,List.map_map,simulated,Function.comp_def,pairUp,liftA]

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
def General (n : ℕ) (μ : Measure Ω) (ε Q : ℝ) : Prop :=
  ∃ (ask : Ω → Rule (Cell n) (ℚ × ℚ)) (out : Ω → Report n → Actions n)
    (Y : Bi n → Ω → Actions n) (C : Bi n → Ω → ℝ) (W : Bi n → Set Ω),
    ∀ A : Bi n, bounded A →
      (∀ w, ∃ t, ∀ k, t ≤ k → let h := Adaptive.run (ask w) (fun _ => A) k
        out w h = Y A w ∧ ((addresses h).card:ℝ) = C A w) ∧
      MeasurableSet (W A) ∧ 2/3 ≤ μ.real (W A) ∧
      (∀ w ∈ W A, Nash A ε (Y A w)) ∧
      Integrable (C A) μ ∧ (∫ w, C A w ∂μ) ≤ Q

theorem reduction (h : General n μ s Q) : HaltingColumn n μ (2*s) Q := by
  obtain ⟨ask,out,Y,C,W,ok⟩ := h
  refine ⟨fun w => simulated (ask w),fun w h => (out w (enrich h)).2,
    fun A w => (Y (liftA A) w).2,fun A => C (liftA A),fun A => W (liftA A),?_⟩
  intro A hA
  obtain ⟨stop,hm,hp,hwin,hi,hq⟩ := ok (liftA A) (liftOk hA)
  refine ⟨?_,hm,hp,fun w hw => Edge2.gapSecure A _ _ (sumGap A _ (hwin w hw)),hi,hq⟩
  intro w
  obtain ⟨t,ht⟩ := stop w
  refine ⟨t,?_⟩
  intro k hk
  have e := ht k hk
  dsimp only at e
  rw [← answers] at e
  rw [costSame] at e
  exact ⟨congrArg Prod.snd e.1,e.2⟩

#print axioms sumGap
#print axioms costSame
#print axioms answers
#print axioms reduction
end
end Complexity

