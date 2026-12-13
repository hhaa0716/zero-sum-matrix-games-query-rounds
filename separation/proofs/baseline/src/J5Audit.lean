import J5Playback
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

namespace Controller
variable {σ : Type} (S : Controller n T K σ) (A : Board n)

theorem response (j : Fin T) (L R : Log n T K)
    (same : ∀ i : Fin T, i.val ≤ j.val → L i=R i) :
    (scenario S J A).2 (j,L)=(scenario S J A).2 (j,R) := by
  have eq : trim L j = trim R j := by
    refine Prod.ext rfl ?_
    funext i
    simp only [trim,same j le_rfl]
    by_cases l : i.val ≤ j.val
    · simp only [if_pos l,same i l]
    · simp only [if_neg l]
  have val : wages A (j.val+1) L = wages A (j.val+1) R := by
    funext i
    by_cases l : i.val < j.val+1
    · simp only [wages,if_pos l,same i (Nat.le_of_lt_succ l)]
    · simp only [wages,if_neg l]
  have st := previous S A L R (t:=j.val) (fun i h => same i h.le)
  simp only [scenario,askAt,val,st,eq]

def held (x : Page n K) (j : ℕ) : Team n := if j<x.done then (x.book j).1 else x.I.S
def flag (x : Page n K) (j : ℕ) : Bool := if j<x.done then true else x.active
def answer (x : Page n K) (j : Fin T) := (scenario S K A).2 (j,journal T x)
def members (f : Path n K) (u : Team n) :=
  ∀ i, (true,(f i).1)∈u ∧ (false,(f i).2)∈u
def overflow (N : ℕ) (x : Page n K) := ∃ a : Bool, N < (x.I.S.filter fun i => i.1=a).card

structure Logbook (N : ℕ) (u : Team n) (x : Page n K) : Prop where
  first : held x 0=u
  initial : flag x 0=true
  each : ∀ j : Fin T, j.val<x.done →
    guarded (held x j.val) ∧ fit N (held x j.val) ∧ members (paths x j.val) (held x j.val) ∧
    held x (j.val+1)=held x j.val ∪ (answer S A x j).2 ∧
    flag x (j.val+1)=(answer S A x j).1

variable [NeZero n] {u : Team n} {x : Page n K}

theorem audit (h : Trace N u (scenario S K A) x) : Logbook S A N u x := by
  induction h with
  | init => exact ⟨rfl,rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | @step x old t ht done go y good ih =>
    let d := (scenario S K A).2 (key x y ht)
    let z := advance x y d t
    have back (j : ℕ) (hj : j<t) : z.book j=x.book j := Function.update_of_ne hj.ne _ _
    have old_held j (hj : j≤t) : held z j=held x j := by
      rcases Nat.lt_or_eq_of_le hj with l|rfl
      · simp only [held,show z.done=t+1 from rfl,done,if_pos l,if_pos (Nat.lt_succ_of_lt l),back j l]
      · simp [held,z,advance,write,done]
    have old_flag j (hj : j≤t) : flag z j=flag x j := by
      simp only [flag,show z.done=t+1 from rfl,done,if_pos (Nat.lt_succ_of_le hj),go.1,ite_self]
    refine ⟨(old_held _ (Nat.zero_le _)).trans ih.first,
      (old_flag _ (Nat.zero_le _)).trans ih.initial,?_⟩
    intro j l
    change j.val<t+1 at l
    change guarded (held z _) ∧ fit N (held z _) ∧ members (paths z _) (held z _) ∧
      held z _=held z _ ∪ (answer S A z j).2 ∧ flag z _=(answer S A z j).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|e
    · have eq : answer S A z j=answer S A x j :=
        response S A j _ _ (fun i h => back i (lt_of_le_of_lt h lt))
      have p : paths z j=paths x j := congrArg Prod.snd (back _ lt)
      rw [old_held _ lt.le,p,old_held _ lt,old_flag _ lt,eq]
      exact ih.each j (lt.trans_eq done.symm)
    · have ej : j = ⟨t,ht⟩ := Fin.ext e
      have eq : answer S A z j=d := by subst j;rfl
      have cur : held z t = x.I.S := by simp [held,z,advance,write]
      have f : paths z t = y.f := by simp [paths,z,advance,write]
      rw [e,cur,f,eq]
      exact ⟨old.valid.2.1,go.2,good.2.2.2,by simp [held,z,advance],by simp [flag,z,advance]⟩

omit [NeZero n] in
theorem paid_exact (x : Page n K) (j : Fin T) (hj : j.val<x.done) (k : Fin K) :
    actual T A x j k=A (paths x j k) := by simp [actual,wages,hj,paths]

theorem stopped {H : ℝ} (c : Correct S N u H A x) :
    Logbook S A N u x ∧ x.done ≤ T ∧
    (x.done<T → x.active=false ∨ overflow N x) ∧
    (0<T → fit N u → 0<x.done) := by
  have bk := audit S A c.1.1
  refine ⟨bk,c.1.2.1,?_,?_⟩
  · intro lt
    by_cases a : x.active=false
    · exact Or.inl a
    have g : ¬fit N x.I.S := fun h => lt.ne (c.1.2.2 ⟨by simpa using a,h⟩)
    unfold fit at g
    push Not at g
    exact Or.inr g
  · intro ht hu
    by_contra! l
    have e := Nat.eq_zero_of_le_zero l
    have h1 := bk.first
    have h2 := bk.initial
    simp only [flag,held,e,lt_self_iff_false,if_false] at h1 h2
    have r := c.1.2.2 ⟨h2,h1.symm ▸ hu⟩
    omega

#print axioms stopped
#print axioms paid_exact
end Controller
end
end Review.Engine.Paired