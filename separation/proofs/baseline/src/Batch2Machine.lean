import Batch2Replay
import Batch2Reward

/-! The speculative phase picks a completion satisfying all paid proposals.
Before the block closes its simulated path is forced to be the true one.
The second phase can now pay for the actual selected labels. -/
namespace Batch2.Run.Replay
open Lot BinaryReduction.FrontTwoBatch
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
variable {G : Type} {n T B K b L : ℕ} [NeZero n]
variable {r : Replay G n T B K} {a c g : G}

abbrev Requests (n L : ℕ) := Bool → Fin L → Fin n

def fits (A : G → Board n) (Q : Requests n L) (u v : Lines n L) (a : G) :=
  ∀ s i, line s (A a) (Q s i) = pick s (u,v) i

def extend (r : Replay G n T B K) (b : ℕ) (g : G)
    (Q : Requests n L) (u v : Lines n L) :=
  if e : ∃ c, r.sync b c g ∧ fits r.A Q u v c then e.choose else g

def fill (r : Replay G n T B K) (b : ℕ) (g a : G) (Q : Requests n L) :=
  r.extend b g Q (fun i j => r.A a (Q false i,j)) (fun i j => r.A a (j,Q true i))

theorem fill_ok (h : r.sync b a g) (Q : Requests n L) :
    let c := r.fill b g a Q
    r.sync b a c ∧ ∀ s i, line s (r.A a) (Q s i) = line s (r.A c) (Q s i) := by
  let u := fun i j => r.A a (Q false i,j)
  let v := fun i j => r.A a (j,Q true i)
  have e : fits r.A Q u v a := by intro s i;cases s <;> rfl
  have w : ∃ c, r.sync b c g ∧ fits r.A Q u v c := ⟨a,h,e⟩
  change r.sync b a (r.extend b g Q u v) ∧ _
  have ok : r.sync b (r.fill b g a Q) g ∧ fits r.A Q u v (r.fill b g a Q) := by
    change r.sync b (r.extend b g Q u v) g ∧ fits r.A Q u v (r.extend b g Q u v)
    rw [extend,dif_pos w]
    exact w.choose_spec
  exact ⟨h.trans ok.1.symm,fun s i => (e s i).trans (ok.2 s i).symm⟩

theorem old_lines (h : r.sync b a c) {i : ℕ} (hi : i < r.time b a) (s : Bool) :
    line s (r.A a) (pick s (step (r.route a) i)).1 =
    line s (r.A c) (pick s (step (r.route a) i)).1 := by
  apply h.compatible i hi s
  exact Or.inl (by unfold time;rw [cut_begin];exact hi)

theorem after_reveal (align : r.sync b a c)
    (e : trim (r.time (b+1) a) (r.route a) = trim (r.time (b+1) a) (r.route c)) :
    r.sync (b+1) a (r.fill b c a (r.deferred b c)) := by
  obtain ⟨agree,lines⟩ := fill_ok align (r.deferred b c)
  apply sync_of
  intro i hi s _
  by_cases old : i < r.time b a
  · exact old_lines agree old s
  have len : r.time (b+1) a ≤ r.time b a + B := Clock.length _ _ _ _ _
  let l : Fin B := ⟨i-r.time b a,by omega⟩
  have eq : r.time b c+l.val = i := by rw [← align.1];dsimp only [l];omega
  have f := lines s l
  unfold deferred at f
  rw [eq,← step_known e hi] at f
  exact f

variable [Nonempty G] [NeZero T]

def machine (r : Replay G n T B K) : Solver n B G G where
  initial := Classical.arbitrary G
  propose b g := (r.propose b g false,r.propose b g true)
  play b g := r.extend b g (r.propose b g)
  deferred b c := (r.deferred b c false,r.deferred b c true)
  reveal b c := r.extend b c (r.deferred b c)
  decode g := result (r.A g) (r.route g)

variable [Fintype G] {v : Table G n T}

omit [Nonempty G] [NeZero T] in
theorem prefix_forced (hv : ∀ k, Prob (v k)) (hd : 0 < draw v r.d)
    (h : r.sync b a g) :
    let c := r.fill b g a (r.propose b g)
    trim (r.time (b+1) a) (r.route a) = trim (r.time (b+1) a) (r.route c) := by
  intro c
  obtain ⟨align,lines⟩ := fill_ok h (r.propose b g)
  apply shared r.A B K a r.d (Clock.horizon _ _ _ _ _)
  intro j hj
  apply view_iff.mpr
  refine ⟨rfl,?_⟩
  intro i hi s hs
  by_cases old : i < r.time b a
  · exact old_lines align old s
  have late : r.time b a ≤ i := le_of_not_gt old
  have normal : (pick s (step (r.route a) i)).2 = false := by
    apply hs.resolve_left
    change ¬i < cut B K j (r.route a)
    rw [cut_interval (x:=r.route a) (B:=B) (K:=K) (b:=b) (late.trans hi.le) hj]
    exact old
  obtain ⟨l,le⟩ := in_proposal hv hd h late (hi.trans hj) s normal
  have f := lines s l
  rw [le] at f
  exact f

theorem aligns (hv : ∀ k, Prob (v k)) (hd : 0 < draw v r.d) (a : G) (b : ℕ) :
    r.sync b a (r.machine.execute (r.A a) b) := by
  induction b with
  | zero => exact sync_zero _ _ _
  | succ b ih =>
    exact after_reveal (fill_ok ih (r.propose b _)).1 (prefix_forced hv hd ih)

theorem machine_result (hv : ∀ k, Prob (v k)) (hd : 0 < draw v r.d)
    (hb : 0 < B) (hk : 0 < K) (a : G) {m : ℕ}
    (hm : Clock.used T B K (charge (r.route a)) ≤ m) :
    r.machine.result m (r.A a) = result (r.A a) (r.route a) := by
  have e := (aligns hv hd a m).viewEq
  have done : r.time m a = T := complete hb hk hm
  rw [done] at e
  exact (result_eq B K hb hk e).symm

#print axioms prefix_forced
#print axioms aligns
#print axioms machine_result
end
end Batch2.Run.Replay

