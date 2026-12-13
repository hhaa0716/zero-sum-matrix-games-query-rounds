import J5Credit
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


def paths (x : Page n K) : ℕ → Path n K := fun t => (x.book t).2
def tally (A : Board n) (x : Page n K) (i : Label n) (r t : ℕ) :=
  ∑ j∈Ico r t, dev A (paths x j) i

def Intervals (A : Board n) (x : Page n K) :=
  ∀ r t, r<t → t≤x.done → ∀ i∈(x.book r).1, tally A x i r t ≤ 1/8

structure Protect (T : ℕ) (u : Team n) (A : Board n) (x : Page n K) : Prop where
  incl : ∀ r<x.done, u ⊆ (x.book r).1
  past : Intervals A x
  last : ∀ r<x.done, ∀ i∈(x.book r).1, i∈x.I.S ∧
    tally A x i r x.done ≤ credit T K x.done x.I.W i

variable [NeZero n] {A : Board n} {u : Team n} {x : Page n K}

theorem Trace.protect (hK : 0<K) (sz : K=size n T) (hA : ∀ c,A c ∈ Set.Icc (0:ℚ) 1)
    {D : Script n T K} (h : Trace N u (grid K A,D) x) :
    Protect T u A x := by
  induction h with
  | init => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h g => (Nat.not_lt_zero _ (h.trans_le g)).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @step x old t ht done _ y good ih =>
    let z := advance x y (D (key x y ht)) t
    have oldbook j (hj : j<t) : z.book j = x.book j :=
      Function.update_of_ne hj.ne _ _
    have now : z.book t = (x.I.S,y.f) := Function.update_self ..
    have eq (i : Label n) (r w : ℕ) (hw : w≤t) :
        tally A z i r w = tally A x i r w := by
      unfold tally paths
      exact sum_congr rfl fun j hj => by rw [oldbook j ((mem_Ico.mp hj).2.trans_le hw)]
    have last : ∀ r<t+1, ∀ i∈(z.book r).1, i∈z.I.S ∧
        tally A z i r (t+1) ≤ credit T K (t+1) z.I.W i := by
      intro r hr i hi
      have lo : i∈x.I.S ∧ tally A x i r t ≤ credit T K t x.I.W i := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with lt|rfl
        · rw [oldbook r lt] at hi
          rw [← done]
          exact ih.last r (lt.trans_eq done.symm) i hi
        · rw [now] at hi
          refine ⟨hi,?_⟩
          simpa [tally] using (credit_nn (T:=T) (K:=K) (t:=r) old.valid.1 i)
      refine ⟨mem_union_left _ lo.1,?_⟩
      have a : tally A z i r (t+1) = tally A x i r t + dev A y.f i := by
        rw [← eq i r t le_rfl,tally,sum_Ico_succ_top (Nat.le_of_lt_succ hr)]
        simp only [tally,paths,now]
      rw [a]
      change _ ≤ credit T K (t+1) y.W i
      have d := good.2.2.1 i lo.1
      have f := lo.2
      unfold credit at f ⊢
      push_cast
      rw [add_div]
      dsimp only at d
      linarith only [f,d,transfer hK hA y.f i]
    refine ⟨?_,?_,last⟩
    · intro r hr
      change r<t+1 at hr
      change u ⊆ (z.book r).1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with lt|e
      · rw [oldbook r lt]; exact ih.incl _ (lt.trans_eq done.symm)
      · rw [e,now]; exact old.valid.2.2
    · intro r w lr hw i hi
      change w≤t+1 at hw
      change i∈(z.book r).1 at hi
      change tally A z i r w ≤ _
      rcases Nat.lt_or_eq_of_le hw with lt|e
      · have l := Nat.le_of_lt_succ lt
        rw [oldbook r (lr.trans_le l)] at hi
        rw [eq i r w l]
        exact ih.past r w lr (l.trans_eq done.symm) i hi
      · subst w
        exact (last r lr i hi).2.trans
          (credit_top good.2.1 (NeZero.pos n) (by omega) hK sz ht i)

omit [NeZero n] in
theorem Protect.hot (p : Protect T u A x) (bound : x.done≤T) (c : Cover T K H A u) :
    ∀ t≤x.done, ((Engine.hot t A (paths x)).card:ℝ) ≤ H := by
  intro t ht
  refine c t (ht.trans bound) _ ?_
  intro i hi r w h hw
  rcases Nat.lt_or_eq_of_le h with l|e
  · exact p.past r w l (hw.trans ht) i (p.incl _ (l.trans_le (hw.trans ht)) hi)
  · subst w;simp

#print axioms Trace.protect
#print axioms Protect.hot
end
end Review.Engine.Paired