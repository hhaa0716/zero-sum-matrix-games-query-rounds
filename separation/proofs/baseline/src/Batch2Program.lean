import Batch2Realize

/-! Eliminate all priors even if their tape alphabets and machines differ.
Compress an arbitrary collection of programs to their binary profiles on
the finite grid before invoking the finite minimax theorem. -/
namespace Batch2
open Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n T B K : ℕ} {U : ℝ} {G S M : Type} [Fintype G]
variable [NeZero T] [NeZero n]

def profile (A : G → Board n) (m : ℕ) (ε : ℝ) (C : Solver n B S M) (i : G) :=
  decide (valid ε (A i) (C.result m (A i)))

abbrev Code (S M : Type) (B : ℕ) (A : G → Board n) (m : ℕ) (ε : ℝ) :=
  {f : G → Bool // ∃ C : Solver n B S M, profile A m ε C = f}

def risk {A : G → Board n} {m : ℕ} {ε : ℝ} (i : G) (t : Code S M B A m ε) : ℝ :=
  if t.val i then 0 else 1

omit [NeZero n] [Fintype G] in
theorem risk_eq {A : G → Board n} {m : ℕ} {ε : ℝ} (i : G) (t : Code S M B A m ε) :
    risk i t = loss ε (A i) (t.property.choose.result m (A i)) := by
  have e := congrFun t.property.choose_spec i
  unfold risk
  rw [← e]
  simp [profile,loss]

theorem pure_program {A : G → Board n} {p : G → ℝ} (a : Simulator S M A p T B K)
    (h : Parameters n T B K U) :
    ∃ t : Code S M B A (cap T B) (32768*(U/T)), E p (fun i => risk i t) ≤ 1/8 := by
  let f := fun i u => loss (32768*(U/T)) (A i) ((a.program u).result (cap T B) (A i))
  have avg : E p (fun i => E a.q (f i)) ≤ 1/8 := simulator_loss a h
  rw [exchange p a.q f] at avg
  have ex : ∃ u, E p (fun i => f i u) ≤ 1/8 := by
    by_contra! larger
    have some : ∃ t, 0 < a.q t := by
      by_contra! z
      have le := sum_nonpos (s:=univ) (f:=a.q) (fun t _ => z t)
      linarith [a.prob.2]
    obtain ⟨t,ht⟩ := some
    have lt : E a.q (fun _ => 1/8) < E a.q (fun u => E p (fun i => f i u)) :=
      sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (larger u).le (a.prob.1 u))
        ⟨t,mem_univ _,mul_lt_mul_of_pos_left (larger t) ht⟩
    rw [E_const a.prob] at lt
    exact (not_lt_of_ge avg) lt
  obtain ⟨u,hu⟩ := ex
  refine ⟨⟨_,a.program u,rfl⟩,?_⟩
  simpa [risk,profile,f,loss] using hu

theorem finite_program [Nonempty G] {A : G → Board n}
    (h : Parameters n T B K U)
    (bayes : ∀ p, Prob p → Nonempty (Simulator S M A p T B K)) :
    ∃ (D : Type) (_ : Fintype D) (k : ℕ) (m : D → ℕ) (C : D → Solver n B S M),
    (∑ t, m t) = 2^k ∧ ∀ i, E (fun t => (m t:ℝ)/(2:ℝ)^k)
      (fun t => loss (32768*(U/T)) (A i) ((C t).result (cap T B) (A i))) < 1/4 := by
  let D := Code S M B A (cap T B) (32768*(U/T))
  have pure (p : G → ℝ) (hp : Prob p) : ∃ t : D, E p (fun i => risk i t) ≤ 1/8 :=
    pure_program (bayes p hp).some h
  let : Nonempty D :=
    ⟨(pure _ (single_mem_stdSimplex ℝ (Classical.arbitrary G))).choose⟩
  have det (p : G → ℝ) (hp : Prob p) :
      ∃ q : D → ℝ, Prob q ∧ E p (fun i => E q (risk i)) ≤ 1/8 := by
    obtain ⟨t,e⟩ := pure p hp
    refine ⟨_,single_mem_stdSimplex ℝ t,?_⟩
    have pureRisk (i : G) : E (Pi.single t (1:ℝ)) (risk i) = risk i t := by
      unfold E
      rw [sum_eq_single t]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · simp
    simpa only [pureRisk] using e
  obtain ⟨q,hq,good⟩ := remove_prior (fun i (t : D) => risk i t) det
  let k := 16 * Fintype.card D
  have hk : 16 * Fintype.card D < 2^k := Nat.lt_two_pow_self
  obtain ⟨m,eq,e⟩ := integer_weights hq (2^k) (by positivity)
  refine ⟨D,inferInstance,k,m,fun t => t.property.choose,eq,?_⟩
  intro i
  have bound := e (risk i) (by intro t;unfold risk;split <;> norm_num)
    (by intro t;unfold risk;split <;> norm_num)
  push_cast at bound
  have rem : (Fintype.card D:ℝ) / 2^k < 1/16 := by
    rw [div_lt_iff₀ (by positivity)]
    have le : 16 * (Fintype.card D:ℝ) < (2:ℝ)^k := by exact_mod_cast hk
    linarith
  have fin : E (fun t => (m t:ℝ)/(2:ℝ)^k) (risk i) < 1/4 := by linarith [good i]
  simpa only [← risk_eq] using fin

#print axioms pure_program
#print axioms finite_program
end
end Batch2

