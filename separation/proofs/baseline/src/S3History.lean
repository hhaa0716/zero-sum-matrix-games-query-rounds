import S3Base

/-! Choose one common action for each visible state. Only the actually
attained visible states need to form a finite set. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J M : ℕ} [NeZero n] {S V D : Type} {Q ε : ℝ}
variable (P : Protocol n S V D M Q ε)

abbrev Requests (n J : ℕ) := Grid n J → ℕ → Finset (Cell n)

def agree (q : Requests n J) (a b : Grid n J) (t : ℕ) :=
  ∀ j < t, ∀ c ∈ q a j, board a c = board b c

def causal (q : Requests n J) (t : ℕ) :=
  ∀ i < t, ∀ a b : Grid n J, agree q a b i → q a i = q b i

def paid (q : Requests n J) (a : Grid n J) (t : ℕ) :=
  ∑ j ∈ range t, (q a j).card

omit [NeZero n] in
theorem paid_next (q : Requests n J) (a : Grid n J) (t : ℕ) :
    paid q a (t+1) = paid q a t + (q a t).card := sum_range_succ _ _

theorem Protocol.select (hJ : 0 < J) {t : ℕ} (ht : t < M) {p : Grid n J → ℝ}
    (hp : Prob p) (x : Grid n J → S) (ok : ∀ a, P.ok (board a) t (x a)) :
    ∃ f : V → D, E p (fun a =>
      P.pot (board a) (t+1) (P.update (board a) (x a) (f (P.visible (x a))))) ≤
        E p (fun a => P.pot (board a) t (x a)) := by
  let h := fun a => P.visible (x a)
  let w := fun v a => if h a = v then p a else 0
  have localBound (v : V) := P.progress J hJ t ht (w v) x v
    (fun a => ite_nonneg (hp.1 a) le_rfl) ok
    (fun a ha => by by_contra e;exact ha (if_neg e))
  choose f hf using localBound
  refine ⟨f,?_⟩
  have all := sum_nonpos (s:=univ.image h) (fun v _ => hf v)
  rw [sum_comm] at all
  apply sub_nonpos.mp
  rw [← E_sub]
  apply le_trans _ all
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  have mem : h a ∈ univ.image h := mem_image_of_mem _ (mem_univ _)
  simp only [w,ite_mul,zero_mul,sum_ite_eq,mem,if_true]
  rfl

/-- Each unbounded plan is a function of the full grid input only on
paper. Agreement of its observations forces equality of all later choices
until a new distinguishing response. -/
theorem Protocol.prefix (hJ : 0 < J) {p : Grid n J → ℝ} (hp : Prob p) (t : ℕ) (ht : t ≤ M) :
    ∃ (q : Requests n J) (x : Grid n J → S),
      Thin.causal q t ∧ (∀ a b, agree q a b t → P.visible (x a) = P.visible (x b)) ∧
      (∀ a, P.ok (board a) t (x a)) ∧ (∀ a, (P.cost (P.visible (x a))) = paid q a t) ∧
      E p (fun a => P.pot (board a) t (x a)) ≤ 1/8 := by
  induction t with
  | zero =>
    obtain ⟨x,h0,ok,e⟩ := P.initial J hJ p hp
    exact ⟨fun _ _ => ∅,fun _ => x,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ _ => rfl,ok,fun a => by simpa [paid] using h0,e⟩
  | succ t ih =>
    obtain ⟨q,x,next,obs,ok,cost,old⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨f,le⟩ := P.select hJ ht hp x ok
    let d := fun a => f (P.visible (x a))
    let u := fun a j => if j=t then P.ask (P.visible (x a)) (d a) else q a j
    let y := fun a => P.update (board a) (x a) (d a)
    have eq (a) (j) (hj : j < t) : u a j = q a j := if_neg hj.ne
    have cur (a) : u a t = P.ask (P.visible (x a)) (d a) := if_pos rfl
    have past {j : ℕ} {a b} (l : j ≤ t) (e : agree u a b j) : agree q a b j := by
      intro i hi c hc
      exact e i hi c ((eq a i (hi.trans_le l)).symm ▸ hc)
    have fix {a b} (e : agree u a b t) : P.visible (x a) = P.visible (x b) :=
      obs a b (past le_rfl e)
    have inv (a : Grid n J) := P.preserve J hJ a t ht (x a) (d a) (ok a)
    refine ⟨u,y,?_,?_,fun a => (inv a).1,?_,le.trans old⟩
    · intro i hi a b e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · rw [eq a i l,eq b i l,next i l a b (past l.le e)]
      · rw [cur,cur]
        unfold d
        rw [fix e]
    · intro a b e
      have h := fix (a:=a) (b:=b) (fun j hj => e j (Nat.lt_succ_of_lt hj))
      have de : d a = d b := congrArg f h
      unfold y
      rw [← de]
      apply P.causal _ _ _ _ _ h
      intro c hc
      exact e t (Nat.lt_succ_self _) c (by rw [cur];exact hc)
    · intro a
      have prev : paid u a t = paid q a t := by
        exact sum_congr rfl (fun j hj => congrArg Finset.card (eq a j (mem_range.mp hj)))
      rw [paid_next,prev,cur,← cost]
      exact (inv a).2

#print axioms Protocol.select
#print axioms Protocol.prefix
end
end Thin
