import PaperExternalBills
import PaperExternalCoins

/-!
Lemma 7 for actual outside programs. The source for a stage is the product
of a finite chooser tape and a single list of screen positions. Each
completed stage consumes exactly one such pair. The measurements below
are made on the emitted trajectory, never used for control flow.
-/
namespace Review.Scan.OpenRule
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Review.Engine Bandit Filter
open scoped Classical
noncomputable section
variable {n K N T j m r : ℕ} {W α : ℝ} {G Ω Y : Type}

abbrev Roll (G : Type) (j T K : ℕ) (W : ℝ) := Fin j → G × Draw T K W

variable [NeZero n] [Fintype G] {C : chooser n T K N} (c : Coins C G)
  (R : Program Y n T K W r) (D u : Team n) (A B : Board n)

/-- Forward chronological transcript. Only the current coin pair is exposed
to the step, and the external script sees only the selected plan and list. -/
def journey : (j : ℕ) → ℕ → Page n K → Memory Y n T K W → Roll G j T K W →
    List (Frame Y n T K W)
  | 0, _, _, _, _ => []
  | j+1, t, x, y, z =>
    if h : eligible T N t x.I ∧ R.halted y t x = false then
      let P := tool (c.pick t x.I h.1 (z 0).1)
      let e := perform N R D A t x y P (z 0).2
      e :: journey j (t+1) e.post (y.push e) (Fin.tail z)
    else []

theorem journey_visible (j t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (z : Roll G j T K W)
    (h : ∀ e ∈ journey c R D A j t x y z, ∀ q ∈ e.raw D, ∀ i ∈ q.1, A i = B i) :
    journey c R D A j t x y z = journey c R D B j t x y z := by
  induction j generalizing t x y with
  | zero => rfl
  | succ j ih =>
    rw [journey] at h
    rw [journey, journey]
    split
    next he =>
      rw [dif_pos he] at h
      have eq := perform_visible N R D A B t x y (tool (c.pick t x.I he.1 (z 0).1))
        (z 0).2 (h _ List.mem_cons_self)
      dsimp only
      rw [← eq]
      exact congrArg (List.cons _) (ih _ _ _ (Fin.tail z)
        (fun e a => h e (List.mem_cons_of_mem _ a)))
    next => rfl

theorem journey_checked (j t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (z : Roll G j T K W) :
    (journey c R D A j t x y z).length ≤ j ∧
      ∀ e ∈ journey c R D A j t x y z, e.checked N r D := by
  induction j generalizing t x y with
  | zero => simp [journey]
  | succ j ih =>
    rw [journey]
    split
    next he =>
      let g := c.pick t x.I he.1 (z 0).1
      let e := perform N R D A t x y (tool g) (z 0).2
      obtain ⟨len, chk⟩ := ih (t+1) e.post (y.push e) (Fin.tail z)
      refine ⟨Nat.succ_le_succ len, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hm
      · exact perform_checked N R D A t x y (z 0).2 g
      · exact chk f hm
    next => simp

/-- The first crossing of one is a proposal, whether or not the label
was already admitted by the other rule. -/
def Frame.proposals (e : Frame Y n T K W) (D : Team n) :=
  D.filter (fun i => e.prior.r i ≤ 1 ∧ 1 < add (e.prior.r i) (e.obs.z i))

abbrev Counts (n : ℕ) := Team n × (Label n → ℝ)

/-- Actual distinct proposals and actual gains on the original board. -/
def accumulate (D : Team n) (A : Board n) (v : Counts n) (e : Frame Y n T K W) :
    Counts n := (v.1 ∪ e.proposals D, fun i => v.2 i + dev A e.obs.y.f i)

def countsAt (D : Team n) (A : Board n) (t : ℕ) (x : Page n K) : Counts n :=
  (tagged D x, fun i => tally A x.F i 0 t)

def meets (D u : Team n) (v : Counts n) : Prop :=
  ((u.card:ℝ) + v.1.card ≤ 32 * limit n / log n) ∧ ∀ i ∈ D, v.2 i < 8

/-- All lengths, including zero and the whole (possibly overflowing) trace. -/
def everyPrefix (D u : Team n) (A : Board n) (v : Counts n) (L : List (Frame Y n T K W)) :
    Prop := ∀ k : ℕ, meets D u ((L.take k).foldl (accumulate D A) v)

omit [NeZero n] in
theorem everyPrefix_cons (v : Counts n) (e : Frame Y n T K W) (L : List (Frame Y n T K W)) :
    everyPrefix D u A v (e :: L) ↔
      meets D u v ∧ everyPrefix D u A (accumulate D A v e) L := by
  constructor
  · intro h
    exact ⟨h 0, fun k => h (k+1)⟩
  · rintro ⟨p,q⟩ (_|k)
    · exact p
    · exact q k

omit [NeZero n] in
theorem accumulate_step (e : Frame Y n T K W)
    (h : e.post = append D e.t e.prior e.obs.y e.obs.z e.action.propose) :
    accumulate D A (countsAt D A e.t e.prior) e = countsAt D A (e.t+1) e.post := by
  rw [h]
  apply Prod.ext
  · ext i
    simp only [accumulate, countsAt, Frame.proposals, tagged, append, mem_union, mem_filter]
    by_cases ht : 1 < e.prior.r i
    · simp [add, ht]
    · simp [ht, le_of_not_gt ht]
  · funext i
    change tally A e.prior.F i 0 e.t + dev A e.obs.y.f i =
      tally A (Function.update e.prior.F e.t e.obs.y.f) i 0 (e.t+1)
    rw [tally_next _ _ _ (Nat.zero_le _), Function.update_self]
    apply congrArg (· + dev A e.obs.y.f i)
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_Ico.mp hj).2.ne]

theorem counts_fresh :
    countsAt D A 0 (fresh u K) = (∅, fun _ => 0) := by
  norm_num [countsAt, tagged, fresh, tally]

def traceLoss (D u : Team n) (A : Board n) (t : ℕ) (x : Page n K) (past : Prop)
    (L : List (Frame Y n T K W)) :=
  mark (¬ (past ∧ everyPrefix D u A (countsAt D A t x) L))

omit [NeZero n] in
theorem traceLoss_nil (t : ℕ) (x : Page n K) (past : Prop) :
    traceLoss (Y:=Y) (T:=T) (W:=W) D u A t x past [] =
      mark (¬ (past ∧ atPrefix D u A t x)) := by
  simp only [traceLoss, everyPrefix, List.take_nil, List.foldl_nil, forall_const]
  rfl

omit [NeZero n] in
theorem traceLoss_step (t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (P : Model n T K) (b : Draw T K W) (past : Prop) (L : List (Frame Y n T K W)) :
    let e := perform N R D A t x y P b
    traceLoss D u A t x past (e :: L) =
      traceLoss D u A (t+1) e.post (past ∧ atPrefix D u A t x) L := by
  let e := perform N R D A t x y P b
  have step : accumulate D A (countsAt D A t x) e = countsAt D A (t+1) e.post :=
    accumulate_step D A e rfl
  change traceLoss D u A t x past (e :: L) = _
  rw [traceLoss, everyPrefix_cons, step, ← and_assoc]
  rfl

/-- The composing compiler has no board argument. The main plan is followed
by exactly one shared query, then the outside script. All three tapes of
replies belong to the history passed to the following stage. -/
def stageTree (N : ℕ) (R : Program Y n T K W r) (D : Team n)
    (t : ℕ) (x : Page n K) (y : Memory Y n T K W) (P : Model n T K) (b : Draw T K W) :
    Script n (Frame Y n T K W) (4096 + (1 + r)) :=
  (realize P).chain fun v past =>
    (Script.query (visited (v.f ∘ b) D ∪ univ.image v.f)).chain fun a _ =>
      let o : Observation n T K W := ⟨P, past, v, b, a, estimate D v b (grid T a)⟩
      (R.respond y t x o).chain (s:=0) fun d own =>
        let z := append D t x v o.z d.propose
        .pure ⟨t, x, o, own, d, z, decide (¬ fits N z.I.S)⟩

omit [NeZero n] in
theorem stageTree_correct (N t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (P : Model n T K) (b : Draw T K W) :
    let p := stageTree N R D t x y P b
    p.exec A = perform N R D A t x y P b ∧
    p.trace A = (perform N R D A t x y P b).raw D := by
  simp only [stageTree, Script.chain_exec, Script.query_exec, Script.chain_trace,
    Script.query_trace, Script.exec, Script.trace, List.append_nil, List.singleton_append]
  simp only [perform, observe, Frame.raw, Observation.batch, Observation.screen, Observation.paired]
  exact ⟨rfl, trivial⟩

/-- Compile the entire interaction into a single decision tree. Only the
tree interpreter is allowed to read the input. -/
def jointTree : (j : ℕ) → ℕ → Page n K → Memory Y n T K W → Roll G j T K W →
    Script n (List (Frame Y n T K W)) (j * (4096 + 1 + r))
  | 0, _, _, _, _ => .pure []
  | j+1, t, x, y, z =>
    if h : eligible T N t x.I ∧ R.halted y t x = false then
      let P := tool (c.pick t x.I h.1 (z 0).1)
      let p := stageTree N R D t x y P (z 0).2
      let s := p.chain fun e _ =>
        (jointTree j (t+1) e.post (y.push e) (Fin.tail z)).map (List.cons e)
      s.widen (by rw [Nat.succ_mul]; omega)
    else .pure []

theorem jointTree_correct (j t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (z : Roll G j T K W) :
    let p := jointTree c R D j t x y z
    let L := journey c R D A j t x y z
    p.exec A = L ∧ p.trace A = L.flatMap (fun e => e.raw D) := by
  induction j generalizing t x y with
  | zero => simp [jointTree, journey, Script.exec, Script.trace]
  | succ j ih =>
    simp only [jointTree, journey]
    split
    next he =>
      let P := tool (c.pick t x.I he.1 (z 0).1)
      let e := perform N R D A t x y P (z 0).2
      obtain ⟨eq1, eq2⟩ := stageTree_correct R D A N t x y P (z 0).2
      obtain ⟨out, log⟩ := ih (t+1) e.post (y.push e) (Fin.tail z)
      dsimp only [e, P] at eq1 eq2 out log
      simp only [Script.widen_exec, Script.widen_trace, Script.chain_exec, Script.chain_trace,
        Script.map_exec, Script.map_trace, List.flatMap_cons, eq1, eq2, out, log, and_self]
    next => simp [Script.exec, Script.trace]

#check jointTree_correct
#print axioms jointTree_correct

/-- The entire future tape is finite. Lists and plan coins are independent,
and unused suffixes integrate to one after a voluntary or mandatory stop. -/
def insideLaw (W : ℝ) (j : ℕ) :=
  tuple j (pairLaw c.p (tuple (samples W T) (uniform K)))

theorem insideLaw_prob (hk : 0 < K) (W : ℝ) (j : ℕ) : Prob (insideLaw c W j) :=
  iid_prob (pairLaw_prob c.prob (iid_prob (uniform_prob hk) _)) _

/-- Exact identity for the failure probability of the executed trace,
without postulating that a history transition has the right law. -/
theorem journey_law (hk : 0 < K) (j t : ℕ) (x : Page n K) (y : Memory Y n T K W)
    (past : Prop) (reach : c.reach t x.I) :
    E (insideLaw c W j) (fun z => traceLoss D u A t x past (journey c R D A j t x y z)) =
      prefixRisk C (adapter N R D A) D u A j t x y past := by
  induction j generalizing t x y past with
  | zero =>
    simp only [journey, traceLoss_nil, prefixRisk, E_const (insideLaw_prob c hk W 0)]
  | succ j ih =>
    rw [prefixRisk]
    by_cases he : eligible T N t x.I ∧ (adapter N R D A).halt y t x = false
    · rw [dif_pos he, insideLaw, pairLaw_step, ← c.exactLaw t x.I he.1 reach]
      change eligible T N t x.I ∧ R.halted y t x = false at he
      apply congrArg (E c.p)
      funext v
      apply congrArg (E (tuple (samples W T) (uniform K)))
      funext b
      let g := c.pick t x.I he.1 v
      let e := perform N R D A t x y (tool g) b
      have next : c.reach (t+1) e.post.I := by
        unfold e
        rw [perform_post]
        exact c.next t x.I reach he.1 g (grid T A) _
      simp only [journey, dif_pos he, Fin.cons_zero, Fin.tail_cons, traceLoss_step]
      rw [show tuple j (pairLaw c.p (tuple (samples W T) (uniform K))) =
        insideLaw c W j from rfl]
      rw [ih (t+1) e.post (y.push e) (past ∧ atPrefix D u A t x) next]
      unfold e
      rw [perform_post]
      rfl
    · rw [dif_neg he]
      change ¬(eligible T N t x.I ∧ R.halted y t x = false) at he
      simp only [journey, dif_neg he, traceLoss_nil, E_const (insideLaw_prob c hk W (j+1))]

#check journey_visible
#check journey_checked
#check journey_law
#print axioms journey_visible
#print axioms journey_checked
#print axioms journey_law

/-- Run from a fixed prior transcript (encoded in the initial private
state) and the augmented starting set. -/
def fullRun (y : Y) (z : Roll G T T K W) :=
  journey c R D A T 0 (fresh u K) ⟨y, false, []⟩ z

theorem fullRun_risk (hk : 0 < K) (y : Y) :
    E (insideLaw c W T) (fun z =>
      mark (¬ everyPrefix D u A (∅, fun _ => 0) (fullRun c R D u A y z))) =
    prefixRisk C (adapter N R D A) D u A T 0 (fresh u K) ⟨y, false, []⟩ True := by
  simpa only [fullRun, traceLoss, counts_fresh, true_and] using
    journey_law c R D u A hk T 0 (fresh u K) ⟨y, false, []⟩ True (c.start u)

theorem fullRun_budget
    (budget : T*(samples W T*(D.card:ℝ)) ≤ 257*D.card*T^2*log W)
    (y : Y) (z : Roll G T T K W) :
    let L := fullRun c R D u A y z
    Spent T N r D L ∧ (designatedCharge L D : ℝ) ≤ 257*D.card*T^2*log W ∧
      ∀ e ∈ L, e.checked N r D := by
  obtain ⟨len, chk⟩ := journey_checked c R D A T 0 (fresh u K) ⟨y, false, []⟩ z
  have s := spent_of_checked T N r D _ len chk
  refine ⟨s, le_trans ?_ budget, chk⟩
  exact_mod_cast s.designated

/-- Lemma 7. One finite internal law is chosen before the designated set,
initial labels and all external programs. The finite external tape is
independent. Queries and costs refer to the actual, possibly stopped log.
The prefix probability is for each fixed rule and input separately. -/
theorem lemma7_external (hu : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℝ, (n:ℝ)^(-α) ≤ s → s < 1 →
      let T := time s
      let W := Fine.W n T
      let K := Engine.size n T
      let m := ⌈quota n⌉₊
      ∃ (C : chooser n T K (limit n)) (G : Type) (_ : Fintype G) (c : Coins C G),
      Prob (insideLaw c W T) ∧ Prob (tuple m (lawLabel n)) ∧
      ∀ (D init : Team n), init.card ≤ 2*⌈(n:ℝ)^(1-(1/2-α)/2)⌉₊ →
      ∀ (Ω Y : Type) [Fintype Ω] (μ : Ω → ℝ), Prob μ →
      ∀ (r : ℕ) (R : Ω → Program Y n T K W r) (y : Ω → (Fin m → Label n) → Y),
        (∀ (A : Board n) (w : Ω) (b : Fin m → Label n) (z : Roll G T T K W),
          let L := fullRun c (R w) D (addSeed init b) A (y w b) z
          let p := jointTree c (R w) D T 0 (fresh (addSeed init b) K) ⟨y w b, false, []⟩ z
          (p.exec A = L ∧ p.trace A = L.flatMap (fun e => e.raw D)) ∧
          Spent T (limit n) r D L ∧
          (designatedCharge L D : ℝ) ≤ 257*D.card*T^2*log W ∧
          ∀ e ∈ L, e.checked (limit n) r D) ∧
        ∀ (A : Board n), (∀ i, A i ∈ Set.Icc (0:ℚ) 1) →
        E μ (fun w => E (tuple m (lawLabel n)) (fun b =>
          E (insideLaw c W T) (fun z =>
            mark (¬ everyPrefix D (addSeed init b) A (∅, fun _ => 0)
              (fullRun c (R w) D (addSeed init b) A (y w b) z))))) ≤ 4100/log n := by
  filter_upwards [lemma7_prefixes hu, pools hu] with n h hp
  intro nz s hs su T W K m
  obtain ⟨C, good⟩ := h s hs su
  obtain ⟨G, fg, ⟨c⟩⟩ := coins_exist C
  have hk : 0 < K := (hp s hs su).kl
  refine ⟨C, G, fg, c, insideLaw_prob c hk W T, iid_prob probLabel m, ?_⟩
  intro D init small Ω Y _ μ hμ r R y
  obtain ⟨cost, risk⟩ := good D init small
  refine ⟨fun A w b z => ⟨jointTree_correct c (R w) D A T 0 (fresh (addSeed init b) K)
    ⟨y w b, false, []⟩ z, fullRun_budget c (R w) D _ A cost (y w b) z⟩, ?_⟩
  intro A ha
  refine le_trans (le_of_eq ?_) (risk A ha Ω (Memory Y n T K W) μ hμ
    (fun w => adapter (limit n) (R w) D A) (fun w b => ⟨y w b, false, []⟩))
  apply congrArg (E μ)
  funext w
  apply congrArg (E (tuple m (lawLabel n)))
  funext b
  exact fullRun_risk c (R w) D (addSeed init b) A hk (y w b)

#check fullRun_risk
#check fullRun_budget
#check lemma7_external
#print axioms lemma7_external

end
end Review.Scan.OpenRule

