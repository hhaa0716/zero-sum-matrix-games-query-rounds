import Batch2Play
import Batch2History

namespace Batch2
open Clock Finset Real
open scoped Classical
noncomputable section
variable {Ω I H : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {F : ℕ → Ω → H} {d : Ω → ℕ → ℕ}
variable {T B K : ℕ} {S R : Trace Ω I}

def Current (A : Ω → I → I → ℝ) (F : ℕ → Ω → H)
    (t : ℕ) (x : Ω) := (A x,F t x)

def Draws (μ : Ω → ℝ) (A : Ω → I → I → ℝ) (F : ℕ → Ω → H) (T : ℕ)
    (labels : ℕ → Ω → I) (Z : ℕ → Ω → I → ℝ) :=
  ∀ t < T, ∀ f : Ω → I → ℝ, Known (Current A F t) f →
    E μ (fun x => f x (labels t x)) = E μ (fun x => E (Z t x) (f x))

/-- The ordinary expectation of rewards is one. The proof only requires
the two marginal action laws conditional on the board and public past. -/
structure Game (μ : Ω → ℝ) (F : ℕ → Ω → H) (T : ℕ) (S R : Trace Ω I) where
  A : Ω → I → I → ℝ
  row : ℕ → Ω → I
  col : ℕ → Ω → I
  rows : Draws μ A F T row S.Z
  cols : Draws μ A F T col R.Z
  first : ∀ t < T, ∀ x i, S.v t x i = A x i (col t x)
  second : ∀ t < T, ∀ x j, R.v t x j = 1-A x (row t x) j

theorem reward_one (hμ : Prob μ) (s : Play μ F T B K d S R) (r : Play μ F T B K d R S)
    (g : Game μ F T S R) (t : ℕ) (ht : t < T) :
    E μ (fun x => E (S.Z t x) (S.v t x) + E (R.Z t x) (R.v t x)) = 1 := by
  let fc := fun x j => E (S.Z t x) (fun i => g.A x i j)
  let fr := fun x i => E (R.Z t x) (fun j => 1-g.A x i j)
  have kc : Known (Current g.A F t) fc := by
    intro x y h
    have e : g.A x = g.A y := congrArg Prod.fst h
    have f : F t x = F t y := congrArg Prod.snd h
    unfold fc
    rw [e,(s.post _ ht.le).known x y f]
  have kr : Known (Current g.A F t) fr := by
    intro x y h
    have e : g.A x = g.A y := congrArg Prod.fst h
    have f : F t x = F t y := congrArg Prod.snd h
    unfold fr
    rw [e,(r.post _ ht.le).known x y f]
  have v1 (x : Ω) : E (S.Z t x) (S.v t x) = fc x (g.col t x) :=
    congrArg (E (S.Z t x)) (funext (g.first t ht x))
  have v2 (x : Ω) : E (R.Z t x) (R.v t x) = fr x (g.row t x) :=
    congrArg (E (R.Z t x)) (funext (g.second t ht x))
  simp only [v1,v2]
  rw [E_add,g.cols t ht fc kc,g.rows t ht fr kr,← E_add]
  apply Eq.trans _ (E_const hμ 1)
  apply congrArg (E μ)
  funext x
  have id (i : I) : fr x i = 1-E (R.Z t x) (g.A x i) := by
    unfold fr
    rw [E_sub,E_const ((r.post t ht.le).prob x)]
  rw [show fr x = fun i => 1-E (R.Z t x) (g.A x i) from funext id]
  unfold fc
  rw [E_sub,E_const ((s.post t ht.le).prob x),exchange (R.Z t x) (S.Z t x)
    (fun j i => g.A x i j)]
  ring

def gap (S R : Trace Ω I) (x : Ω) := S.w x + R.w x - 1

theorem gap_nn (s : Play μ F T B K d S R) (_r : Play μ F T B K d R S)
    (g : Game μ F T S R) (_ht : 0 < T) (x : Ω)
    (compS : ∀ p, Prob p → ∃ t < T, E p (S.v t x) ≤ S.w x)
    (compR : ∀ p, Prob p → ∃ t < T, E p (R.v t x) ≤ R.w x) :
    0 ≤ gap S R x := by
  classical
  let : Nonempty I := ⟨g.row (T-1) x⟩
  by_contra! bad
  have ne : (stdSimplex ℝ I).Nonempty := ⟨S.X x,s.prob x⟩
  obtain ⟨q,hq,p,hp,up,low⟩ :=
    Paper01.GameAlternative.restricted_saddle (g.A x) (stdSimplex ℝ I) ne
      (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I)
  obtain ⟨t,ht,ep⟩ := compS p hp
  obtain ⟨u,hu,eq⟩ := compR q hq
  have hrow := up (g.row u x)
  have hcol := low (Pi.single (g.col t x) 1) (single_mem_stdSimplex ℝ (g.col t x))
  rw [Paper01.GameAlternative.pay_swap (g.A x) (Pi.single (g.col t x) 1)] at hcol
  have col : Paper01.GameAlternative.pay (g.A x) q p ≤ E p (S.v t x) := by
    simpa [Paper01.GameAlternative.dot_apply,Pi.single_apply,E,g.first t ht x,mul_comm] using hcol
  have row : E q (R.v u x) = 1 - ∑ j, g.A x (g.row u x) j * q j := by
    simp only [E,g.second u hu x,mul_sub,mul_one,sum_sub_distrib,hq.2]
    simp only [mul_comm]
  unfold gap at bad
  linarith

/-- Numerical parameter relations required by the statistical analysis. -/
structure Parameters (n T B K : ℕ) (U : ℝ) : Prop where
  t : 0 < T
  grid : T ≤ n
  b : 0 < B
  k : 0 < K
  u : 0 < U
  res : resolution n T ≤ U
  product : (B:ℝ)*K*(log n)^2 ≤ U^2
  large : 3*(B:ℝ) ≤ T
  cutoff : 20*(B:ℝ)^2*log n ≤ (K:ℝ)*T

structure Session (μ : Ω → ℝ) (F : ℕ → Ω → H) (T B K : ℕ)
    (d : Ω → ℕ → ℕ) (S R : Trace Ω I) where
  prob : Prob μ
  full : ∀ x, 0 < μ x
  pub : Public F d
  bit : ∀ x i, d x i ≤ 1
  join : ∀ x i, (d x i:ℝ) ≤ (1-S.O i x)+(1-R.O i x)
  s : Play μ F T B K d S R
  r : Play μ F T B K d R S
  game : Game μ F T S R
  maxS : ∀ x p, Prob p → ∃ t < T, E p (S.v t x) ≤ S.w x
  maxR : ∀ x p, Prob p → ∃ t < T, E p (R.v t x) ≤ R.w x

theorem performance [Nonempty I] (a : Session μ F T B K d S R)
    {U : ℝ} (pars : Parameters (Fintype.card I) T B K U) :
    (∀ x, 0 ≤ gap S R x) ∧ E μ (gap S R) ≤ 1940*U/T ∧
      E μ (fun x => used T B K (d x)) ≤ 2*((T:ℝ)/B) := by
  have ht := pars.t
  have hb := pars.b
  have hk := pars.k
  obtain ⟨_,ker⟩ := kernel_from_range a.prob T a.pub.nested
  have left := a.s.legal a.pub a.prob hb hk a.bit
  have right := a.r.legal a.pub a.prob hb hk a.bit
  refine ⟨fun x => gap_nn a.s a.r a.game ht x (a.maxS x) (a.maxR x),
    expected_gap ker a.full left right ht pars.grid
      hk pars.u pars.res pars.product (reward_one a.prob a.s a.r a.game),?_⟩
  apply (block_expectation a.s a.r a.pub a.prob a.full hb hk a.bit a.join).trans
  have h1 : 3 ≤ (T:ℝ)/B := (le_div_iff₀ (by positivity)).mpr pars.large
  have h2 : 10*B*log (Fintype.card I)/(K:ℝ) ≤ (T:ℝ)/B / 2 := by
    field_simp
    nlinarith only [pars.cutoff]
  linarith

#print axioms reward_one
#print axioms gap_nn
#print axioms performance
end
end Batch2

