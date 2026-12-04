import PathTranscript
import CollisionBound
import UniformCompletion

/-! The adaptive collision bound for the actual relabeled paths, with
independent uniform full row and column permutations. The full matrix
is never exposed to the query rule. -/

namespace Paper01.PathCollision

open Finset Paper01.Adaptive Paper01.Path
open Lean01.UniformCompletion Lean01.CollisionBound
open scoped BigOperators

abbrev World (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Prefix (n : ℕ) := (Fin n → Option (Fin n)) × (Fin n → Option (Fin n))
variable {n k : ℕ}

def labels (h : k+1 ≤ n) (w : World n) : Labels k (Fin n) (Fin n) where
  row i := w.1 (i.castLE h)
  col j := w.2 (j.castLE (by omega))

def batch (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) (t : ℕ)
    (w : World n) : List (Cell n) := ask t (run ask (simulator (labels h w)) t)

noncomputable def badAt (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) (t : ℕ) : Finset (World n) := by
  classical
  exact univ.filter (fun w => ∃ q ∈ batch h ask t w, UnseenEdge (labels h w) t q)

def rowSet (n t : ℕ) : Finset (Fin n) := univ.filter (fun i => 2*i.val < t)
def colSet (n t : ℕ) : Finset (Fin n) := univ.filter (fun j => 2*j.val+1 < t)

def key (t : ℕ) (w : World n) : Prefix n :=
  (fun i => if i ∈ rowSet n t then some (w.1 i) else none,
   fun j => if j ∈ colSet n t then some (w.2 j) else none)

theorem key_eq {t : ℕ} {w v : World n} : key t w = key t v ↔
    (∀ i ∈ rowSet n t, w.1 i = v.1 i) ∧ (∀ j ∈ colSet n t, w.2 j = v.2 j) := by
  constructor
  · intro hh
    constructor
    · intro i hi
      have hh' := congrFun (congrArg Prod.fst hh) i
      simpa [key, hi] using hh'
    · intro j hj
      have hh' := congrFun (congrArg Prod.snd hh) j
      simpa [key, hj] using hh'
  · rintro ⟨hr,hc⟩
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ rowSet n t <;> simp [key,hi,hr]
    · by_cases hi : i ∈ colSet n t <;> simp [key,hi,hc]

theorem batch_on_key (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) {t : ℕ} {w v : World n}
    (hk : key t w = key t v) : batch h ask t w = batch h ask t v := by
  obtain ⟨hr,hc⟩ := key_eq.mp hk
  unfold batch
  apply congrArg (ask t)
  apply same_simulated_prefix
  · intro i hi
    exact hr (i.castLE h) (by simpa [rowSet] using hi)
  · intro j hj
    exact hc (j.castLE (by omega)) (by simpa [colSet] using hj)

private noncomputable def represent (n t : ℕ) (p : Prefix n) : World n :=
  if h : ∃ w : World n, key t w = p then h.choose else (Equiv.refl _, Equiv.refl _)

private theorem represent_ok {t : ℕ} {p : Prefix n} (existsWorld : ∃ w : World n, key t w = p) :
    key t (represent n t p) = p := by classical simp [represent, existsWorld, existsWorld.choose_spec]

def edgePos (h : k+1 ≤ n) (e : Bool × Fin k) : Cell n :=
  ((if e.1 then e.2.succ else e.2.castSucc).castLE h, e.2.castLE (by omega))

def after (t : ℕ) (e : Bool × Fin k) : Prop :=
  t < if e.1 then 2*e.2.val+2 else 2*e.2.val+1

theorem edge_remaining (h : k+1 ≤ n) (e : Bool × Fin k) {t : ℕ} (he : after t e) :
    (edgePos h e).1 ∉ rowSet n t ∧ (edgePos h e).2 ∉ colSet n t := by
  rcases e with ⟨b,j⟩
  cases b <;> simp [after] at he <;> simp [rowSet,colSet,edgePos] <;> omega

theorem unseen_label (h : k+1 ≤ n) (w : World n) (t : ℕ) (q : Cell n)
    (hu : UnseenEdge (labels h w) t q) :
    ∃ e : Bool × Fin k, after t e ∧ endpoint (edgePos h e) w = q := by
  obtain ⟨j,hh⟩ := hu
  rcases hh with ⟨hj,hq⟩ | ⟨hj,hq⟩
  · exact ⟨(false,j),hj,hq.symm⟩
  · exact ⟨(true,j),hj,hq.symm⟩

private theorem prefix_card {t : ℕ} :
    (rowSet n t).card ≤ t ∧ (colSet n t).card ≤ t := by
  have aux (S : Finset (Fin n)) (bound : ∀ i ∈ S, i.val < t) : S.card ≤ t := by
    have hc := S.card_le_card_of_injOn (t := Finset.range t) Fin.val
      (fun i hi => Finset.mem_range.mpr (bound i hi)) (fun _ _ _ _ hi => Fin.ext hi)
    simpa using hc
  constructor
  · exact aux _ (fun i hi => by have hh : 2*i.val < t := (Finset.mem_filter.mp hi).2; omega)
  · exact aux _ (fun i hi => by have hh : 2*i.val+1 < t := (Finset.mem_filter.mp hi).2; omega)

private theorem remaining_card (S : Finset (Fin n)) :
    Fintype.card (Remaining S) = n - S.card := by
  classical
  simp [Remaining, Fintype.card_subtype_compl]

/-- A concrete fixed-coin decision tree. The budget is allowed to depend on the
transcript, but bounds its total number of queries on *every* simulated run. -/
theorem unseen_count (h : k+1 ≤ n) (ask : Rule (Cell n) ℚ) (rounds B : ℕ)
    (hr : rounds ≤ 2*k)
    (budget : ∀ w : World n, ∑ t : Fin rounds, (batch h ask t.val w).length ≤ B) :
    (univ.biUnion (fun t : Fin rounds => badAt h ask t.val)).card * (n-2*k-1)^2 ≤
      Fintype.card (World n) * ((2*k)*B) := by
  classical
  let cost (t : Fin rounds) (p : Prefix n) := (batch h ask t.val (represent n t.val p)).length
  apply adaptive_count (fun (t : Fin rounds) w => key t.val w) cost
      (fun t => badAt h ask t.val) ((n-2*k-1)^2) (2*k) B
  · intro t p
    by_cases existsWorld : ∃ w : World n, key t.val w = p
    · let v := represent n t.val p
      have hv : key t.val v = p := represent_ok existsWorld
      let W := wholeFiber (rowSet n t.val) (colSet n t.val) v.1 v.2
      have memW (w : World n) : w ∈ W ↔ key t.val w = p := by
        rw [←hv, key_eq]
        simp [W,wholeFiber]
      let E := univ.filter (fun e : Bool × Fin k => after t.val e)
      let Q := (batch h ask t.val v).toFinset
      let D := (n-2*k-1)^2
      have hd : D ≤ Fintype.card (Remaining (rowSet n t.val) × Remaining (colSet n t.val)) := by
        rw [Fintype.card_prod, remaining_card, remaining_card]
        obtain ⟨hs,hu⟩ := prefix_card (n := n) (t := t.val)
        have ht := t.isLt
        exact Nat.mul_le_mul (by omega : n-2*k-1 ≤ n-(rowSet n t.val).card)
          (by omega : n-2*k-1 ≤ n-(colSet n t.val).card) |>.trans_eq' (by simp [D,pow_two])
      have loc := cellwise_batch_count W E Q (fun e w => endpoint (edgePos h e) w) D
        (by
          intro e he q _
          obtain ⟨hi,hj⟩ := edge_remaining h e (show after t.val e from (mem_filter.mp he).2)
          let i : Remaining (rowSet n t.val) := ⟨(edgePos h e).1, hi⟩
          let j : Remaining (colSet n t.val) := ⟨(edgePos h e).2, hj⟩
          exact (Nat.mul_le_mul_left _ hd).trans (full_cell_count _ _ v.1 v.2 i j q))
      have sub : ((badAt h ask t.val).filter (fun w => key t.val w = p)) ⊆
          E.biUnion (fun e => W.filter (fun w => endpoint (edgePos h e) w ∈ Q)) := by
        intro w hw
        obtain ⟨hbad,hkey⟩ := mem_filter.mp hw
        obtain ⟨q,hq,hun⟩ : ∃ q ∈ batch h ask t.val w, UnseenEdge (labels h w) t.val q :=
          (mem_filter.mp hbad).2
        obtain ⟨e,he,heq⟩ := unseen_label h w t.val q hun
        refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩, mem_filter.mpr ⟨(memW w).2 hkey, ?_⟩⟩
        rw [heq]
        have hh := batch_on_key h ask (hkey.trans hv.symm)
        simpa [Q,←hh] using hq
      have hE : E.card ≤ 2*k := by
        simpa [Fintype.card_prod] using (Finset.card_le_univ E)
      have hQ : Q.card ≤ cost t p := List.toFinset_card_le _
      have hw : W = univ.filter (fun w : World n => key t.val w = p) := by
        ext w; simpa only [mem_filter,mem_univ,true_and] using memW w
      calc
        _ ≤ _ := (Nat.mul_le_mul_right D (card_le_card sub)).trans loc
        _ ≤ ((2*k)*cost t p) * W.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul hE hQ)
        _ = _ := by rw [hw]; exact Nat.mul_comm _ _
    · have em : (badAt h ask t.val).filter (fun w => key t.val w = p) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro w hw
        exact existsWorld ⟨w,(mem_filter.mp hw).2⟩
      simp [em]
  · intro w
    suffices (∑ t : Fin rounds, cost t (key t.val w)) =
        ∑ t : Fin rounds, (batch h ask t.val w).length by rw [this]; apply budget
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg List.length (batch_on_key h ask (represent_ok ⟨w, rfl⟩))

#print axioms unseen_count
end Paper01.PathCollision
