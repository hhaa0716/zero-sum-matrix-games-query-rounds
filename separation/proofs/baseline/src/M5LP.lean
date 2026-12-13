import Q5Regret
namespace Review.PaperOnline.LP
open Batch2 Real Finset Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
variable {n T : ℕ} [NeZero n] [NeZero T]

abbrev Seq (n T : ℕ) := Fin T → Fin n → Fin (T+1)
abbrev Table (n T : ℕ) := Fin T → Seq n T → Fin n → ℝ

def liftSeq (v : Seq n T) : Streams (Fin n) T := fun t i => (v t i).val/(T:ℝ)
def digit (T : ℕ) (x : ℝ) : Fin (T+1) := ⟨min T ⌊T*x⌋₊,Nat.lt_succ_of_le (min_le_left ..)⟩
def down (x : Streams (Fin n) T) : Seq n T := fun t i => digit T (x t i)

/-- A finite list of probability constraints, nonanticipativity equalities
and one linear comparison inequality per discretized reward stream. -/
def Feasible (p : Table n T) : Prop :=
  (∀ t v, Prob (p t v)) ∧
  (∀ t v u, (∀ j : Fin T,j<t → v j=u j) → p t v=p t u) ∧
  ∀ v, T*(restricted (liftSeq v)).w - 963*resolution n T ≤
    ∑ t,E (p t v) (liftSeq v t)

omit [NeZero n] [NeZero T] in
theorem dimensions :
    Fintype.card (Fin T × Seq n T × Fin n) = T*((T+1)^(n*T)*n) ∧
    Fintype.card (Seq n T) = (T+1)^(n*T) := by
  simp only [Seq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,pow_mul,and_self]

omit [NeZero n] in
theorem digits {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (digit T x).val/(T:ℝ) ≤ x ∧ x ≤ (digit T x).val/(T:ℝ)+1/T := by
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have e : ⌊T*x⌋₊ ≤ T := Nat.floor_le_of_le (by nlinarith [hx.2])
  have f := Nat.floor_le (mul_nonneg tp.le hx.1)
  have g := Nat.lt_floor_add_one ((T:ℝ)*x)
  simp only [digit,min_eq_right e,←add_div]
  constructor
  · rw [div_le_iff₀ tp];linarith
  · rw [le_div_iff₀ tp];linarith

theorem feasible (h : T≤n) : ∃ p : Table n T, Feasible p := by
  obtain ⟨z,hz,vis,le⟩ := Online.min_payoff (I:=Fin n) (T:=T) (by simpa)
  refine ⟨fun t v => z t (liftSeq v),fun t _ => hz t _,?_,?_⟩
  · intro t v u c
    exact vis t _ _ (fun j hj => by funext i;simp [liftSeq,c j hj])
  · intro v
    have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have a (t i) : liftSeq v t i ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨by unfold liftSeq;positivity,(div_le_one tp).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ (v t i).isLt
    simpa only [Fintype.card_fin] using le (liftSeq v) a

theorem works (h : T≤n) (p : Table n T) (l : Feasible p) :
    (∀ t, ∀ x y : Streams (Fin n) T, (∀ j,j<t → x j=y j) → p t (down x)=p t (down y)) ∧
    ∀ x : Streams (Fin n) T, (∀ t i,x t i∈Set.Icc (0:ℝ) 1) →
      T*benchmark x - 964*scale n T ≤ ∑ t,E (p t (down x)) (x t) := by
  constructor
  · intro t x y e;exact l.2.1 t _ _ fun j hj => by funext i;simp [down,e j hj]
  intro x hx
  let y := liftSeq (down x)
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨t,low⟩ := (restricted y).opt (restricted x).p.property
  have v := E_mono (restricted x).p.property (fun i => (digits (T:=T) (hx t i)).2)
  rw [E_add,E_const (restricted x).p.property] at v
  have diff : (restricted x).w ≤ (restricted y).w+1/T :=
    ((restricted x).low t).trans (v.trans (add_le_add low le_rfl))
  have g : T*(restricted x).w ≤ T*(restricted y).w+1 := by
    have d := mul_le_mul_of_nonneg_left diff tp.le
    rwa [mul_add,mul_one_div_cancel tp.ne'] at d
  have big : 1 ≤ resolution n T := by
    have u : (T:ℝ) ≤ n := by exact_mod_cast h
    have a := log_nonneg ((one_le_div tp).mpr u)
    rw [resolution,Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.one_le) (by linarith)
  have f := (l.2.2 (down x)).trans (sum_le_sum fun t _ =>
    E_mono (l.1 _ _) fun i => (digits (T:=T) (hx t i)).1)
  rw [benchmark_eq,scale_eq _ _ (NeZero.pos _) (NeZero.pos _)]
  apply le_trans _ f
  unfold y at *
  linarith

#print axioms dimensions
#print axioms feasible
#print axioms works
end
end Review.PaperOnline.LP

