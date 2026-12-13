import G4ExactModel

/-! A deterministic strategy at each public history induces a random tape
over causal plans. Each plan is sampled before observing any entry. Both
children of every action are sampled, only the one matching the response
will be used. This gives the exact value of the terminal test. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.Adaptive Paper01.FirstReadNormalForm Paper01.ValueQueryModel
open Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch BinaryReduction.WholeWindow
open Paper01.Upper.CausalCompiler Paper01.Upper.CachedCompiler
open MeasureTheory Bandit
open scoped Classical
noncomputable section
variable {n b : ℕ}

structure PathPlan (n b : ℕ) where
  ask : Raw n → ℕ → List (Cell n)
  give : Raw n → Actions n
  causal : Causal (fun _ => True) ask give b
  one : ∀ A t, t < b → (ask A t).length = 1

def blank (p : Actions n) : PathPlan n 0 where
  ask _ _ := []
  give _ := p
  causal := ⟨by intros; rfl, by intros; rfl⟩
  one := by intros; omega

def bit (v : ℚ) := decide (v = 1)

def probe (c : Cell n) (P : Bool → PathPlan n b) (A : Raw n) : ℕ → List (Cell n)
  | 0 => [c]
  | j+1 => (P (bit (A c))).ask A j

theorem probe_agree {c : Cell n} {P : Bool → PathPlan n b} {A B : Raw n} {j : ℕ}
    (h : agree (probe c P) A B (j+1)) :
    A c = B c ∧ agree (P (bit (A c))).ask A B j :=
  ⟨h 0 (by omega) c (by simp [probe]), fun i hi d hd =>
    h (i+1) (by omega) d hd⟩

def step (c : Cell n) (P : Bool → PathPlan n b) : PathPlan n (b+1) where
  ask := probe c P
  give A := (P (bit (A c))).give A
  causal := by
    constructor
    · intro A B ha hb j hj h
      cases j with
      | zero => rfl
      | succ i =>
        obtain ⟨eq,below⟩ := probe_agree h
        rw [probe,probe,← eq]
        exact (P _).causal.next _ _ ha hb i (by omega) below
    · intro A B ha hb h
      obtain ⟨eq,below⟩ := probe_agree h
      rw [← eq]
      exact (P _).causal.final _ _ ha hb below
  one := by
    intro A j hj
    cases j with
    | zero => rfl
    | succ i => exact (P _).one _ i (by omega)

def rawInput (A : MatrixInput n) : Raw n := fun c => A c.1 c.2
def lossInput (A : MatrixInput n) : Loss n := fun i j => -(A i j : ℝ)
def answerBit (z : Bool) : ℝ := if z then -1 else 0
theorem answer_eq (A : MatrixInput n) (ha : Allowed .binary A) (c : Cell n) :
    answerBit (bit (rawInput A c)) = lossInput A c.1 c.2 := by
  change NearModel.Binary A at ha
  rcases ha c.1 c.2 with h|h <;> norm_num [answerBit,bit,rawInput,lossInput,h]

variable [NeZero n]
def goal (s : ℝ) (A : MatrixInput n) (P : PathPlan n b) : ℝ :=
  if gap (lossInput A) (P.give (rawInput A)) ≤ s then 1 else 0

theorem sample (π : Strategy n) (s : ℝ) (b : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω), ∀ h : Past n,
      ∃ (μ : Ω → ℝ) (plan : Ω → PathPlan n b), Prob μ ∧
        ∀ A : MatrixInput n, Allowed .binary A →
        E μ (fun w => goal s A (plan w)) = score π (lossInput A) s b h := by
  induction b with
  | zero =>
    refine ⟨Unit,inferInstance,fun h =>
      ⟨fun _ => 1,fun _ => blank (π h),⟨fun _ => zero_le_one,by simp⟩,?_⟩⟩
    intro A _
    simp [E,goal,blank,score]
    split <;> rename_i hq <;> simp [hq]
  | succ b ih =>
    obtain ⟨Ω,fi,recurse⟩ := ih
    refine ⟨Cell n × (Bool → Ω),inferInstance,?_⟩
    intro h
    choose μ plan hμ hplan using fun (c : Cell n) (z : Bool) =>
      recurse ((c,answerBit z)::h)
    let p := move (π h)
    let q := fun c => Lot.family (μ c)
    let d := Lot.joint p q
    let f := fun w : Cell n × (Bool → Ω) => step w.1 (fun z => plan w.1 z (w.2 z))
    refine ⟨d,f,Lot.joint_prob (move_ok _) (fun c => Lot.family_prob (hμ c)),?_⟩
    intro A hA
    unfold d
    rw [Lot.split,score]
    apply congrArg (E p)
    funext c
    let z := bit (rawInput A c)
    have e := Lot.coordinate (hμ c) z (fun w => goal s A (plan c z w))
    refine e.trans ?_
    rw [hplan c z A hA]
    dsimp only [z]
    rw [answer_eq A hA c]

#print axioms sample
end
end Review.Manuscript.Observed
