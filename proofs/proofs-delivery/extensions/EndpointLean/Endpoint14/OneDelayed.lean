import Endpoint14.OneBoard
import Endpoint14.PrefixCount
import AdaptiveTranscript

/-! On the single-positive-entry dictionary, the first k+1 rounds expose
successive mismatch levels. On each pre-batch prefix the hidden row slot
and one specified unexposed letter are independent coordinates. -/
namespace Endpoint14.OneDelayed

open Paper01.FrontFiber Paper01.Adaptive WordFamily
open scoped Classical

noncomputable section

abbrev Index (k : ℕ) := Fin (2*(k+2)) ⊕ Fin (k+1)

local instance (priority := high) {k : ℕ} : DecidableEq (Index k) :=
  fun x y => Classical.propDecidable (x = y)

def alphabet {k : ℕ} (R m : ℕ) : Index k → Type
  | .inl _ => Fin R
  | .inr _ => Fin m

instance {k R m : ℕ} (j : Index k) : Fintype (alphabet R m j) := by
  cases j <;> exact Fin.fintype _

abbrev World (k R m : ℕ) := (j : Index k) → alphabet R m j
abbrev Cell (k R m : ℕ) := OneBoard.Row k R × OneBoard.Col k m
abbrev Key (k R m : ℕ) := (j : Index k) → Option (alphabet R m j)

variable {k R m : ℕ}

def known (round : ℕ) : Finset (Index k) :=
  Finset.univ.filter (fun j => (match j with | .inl t => t.val | .inr d => d.val) < round)

def slots (w : World k R m) (t : Fin (2*(k+2))) : Fin R := w (.inl t)
def secret (w : World k R m) (d : Fin (k+1)) : Fin m := w (.inr d)
def actual (w : World k R m) (b : Bool) (q : Cell k R m) : ℚ :=
  (OneBoard.board (slots w) (secret w) b q.1 q.2).pay

def hiddenHit (round : ℕ) (q : Cell k R m) (w : World k R m) : Prop :=
  round < k+1 ∧ round < q.1.1.val ∧ ∃ b, actual w b q ≠ 0

theorem one_address (round : ℕ) (v : World k R m) (q : Cell k R m) :
    (Finset.univ.filter (fun w => KeyEq (known round) w v ∧ hiddenHit round q w)).card *
      (R*m) ≤ (Finset.univ.filter fun w => KeyEq (known round) w v).card := by
  classical
  rcases q with ⟨⟨t,u⟩,c⟩
  let q : Cell k R m := ((t,u),c)
  let i : Index k := .inl t
  let d := OneBoard.testedLetter t
  let j : Index k := .inr d
  have witness (w : World k R m) (h : hiddenHit round q w) :
      w i = u ∧ w j = c.1 d ∧ round < t.val ∧ round ≤ d.val := by
    obtain ⟨early,future,b,nz⟩ := h
    have ne : OneBoard.board (slots w) (secret w) b (t,u) c ≠ .zero := by
      intro e
      apply nz
      change (OneBoard.board (slots w) (secret w) b (t,u) c).pay = 0
      rw [e]
      rfl
    obtain ⟨hr,hl,late⟩ := OneBoard.hidden_hit (slots w) (secret w) b round t u c early future ne
    exact ⟨hr,hl.symm,future,late⟩
  by_cases ex : ∃ w, hiddenHit round q w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨_,_,fr,late⟩ := witness w hw
    have hi : i ∉ known round := by simp [known,i]; omega
    have hj : j ∉ known round := by simp [known,j]; omega
    have distinct : i ≠ j := by simp [i,j]
    have count := card_two (known round) v hi hj distinct (u : alphabet R m i)
      (c.1 d : alphabet R m j)
    have cr : Fintype.card (alphabet R m i) = R := Fintype.card_fin _
    have cm : Fintype.card (alphabet R m j) = m := Fintype.card_fin _
    rw [cr,cm] at count
    apply le_trans _ count.le
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro z hz
    obtain ⟨_,same,hit⟩ := Finset.mem_filter.mp hz
    have pair := witness z hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,pair.1,pair.2.1⟩
  · have none (w : World k R m) : ¬ hiddenHit round q w := fun h => ex ⟨w,h⟩
    change (Finset.univ.filter (fun w => KeyEq (known round) w v ∧ hiddenHit round q w)).card *
      (R*m) ≤ _
    simp [none]

def inputKey (round : ℕ) (w : World k R m) : Key k R m := key (known round) w

/-- Reveal the current letter and row only after the batch was selected.
At an as yet hidden bucket the reply is the public background. -/
def sim (w : World k R m) (round : ℕ) (q : Cell k R m) : ℚ :=
  if round < k+1 ∧ q.1.1.val ≤ round then actual w false q else 0

theorem visible_agrees (round : ℕ) (early : round < k+1)
    (w v : World k R m) (b b' : Bool) (q : Cell k R m)
    (same : KeyEq (known (round+1)) w v) (visible : q.1.1.val ≤ round) :
    actual w b q = actual v b' q := by
  rcases q with ⟨⟨t,u⟩,c⟩
  apply congrArg Phase.Entry.pay
  apply OneBoard.visible_agrees (slots w) (slots v) (secret w) (secret v) b b' t u c
  · exact lt_of_le_of_lt visible early
  · apply same (.inl t)
    change t.val ≤ round at visible
    simp [known]
    omega
  · intro d hd
    apply same (.inr d)
    change t.val ≤ round at visible
    simp [known]
    omega

private theorem sim_congr (i t : ℕ) (hi : i < t) (w v : World k R m)
    (eq : inputKey t w = inputKey t v) (q : Cell k R m) : sim w i q = sim v i q := by
  by_cases h : i < k+1 ∧ q.1.1.val ≤ i
  · simp only [sim,if_pos h]
    apply visible_agrees i h.1 w v false false q _ h.2
    intro j hj
    apply (key_eq.mp eq) j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (by omega : i+1 ≤ t)⟩
  · simp only [sim,if_neg h]

theorem history_congr (ask : Rule (Cell k R m) ℚ) (w v : World k R m)
    (t : ℕ) (eq : inputKey t w = inputKey t v) :
    run ask (sim w) t = run ask (sim v) t :=
  run_eq_on_simulated_queries _ _ _ _ (fun i hi q _ => sim_congr i t hi w v eq q)

private def requested (ask : Rule (Cell k R m) ℚ) (round : ℕ) (z : Key k R m) :
    List (Cell k R m) :=
  if hv : ∃ w, inputKey round w = z then
    ask round (run ask (sim (Classical.choose hv)) round) else []

private theorem requested_actual (ask : Rule (Cell k R m) ℚ) (round : ℕ) (w : World k R m) :
    requested ask round (inputKey round w) = ask round (run ask (sim w) round) := by
  have ex : ∃ v, inputKey round v = inputKey round w := ⟨w,rfl⟩
  rw [requested,dif_pos ex,history_congr ask _ w round (Classical.choose_spec ex)]

private def roundHit (ask : Rule (Cell k R m) ℚ) (t : ℕ) (w : World k R m) : Prop :=
  ∃ q ∈ ask t (run ask (sim w) t), hiddenHit t q w

private theorem prefix_batch (round : ℕ)
    (batch : Key k R m → List (Cell k R m)) :
    (Finset.univ.filter (fun w : World k R m =>
      ∃ q ∈ batch (key (known round) w), hiddenHit round q w)).card * (R*m) ≤
      ∑ w : World k R m, (batch (key (known round) w)).length := by
  classical
  apply AssembleFiber.batch_charge
  intro z q
  by_cases hz : ∃ v : World k R m, key (known round) v = z
  · obtain ⟨v,rfl⟩ := hz
    simpa only [Finset.filter_filter,key_eq] using one_address round v q
  · have no (w : World k R m) : key (known round) w ≠ z := fun e => hz ⟨w,e⟩
    simp [no]

private theorem round_charge (ask : Rule (Cell k R m) ℚ) (round : ℕ) :
    (Finset.univ.filter (roundHit ask round)).card * (R*m) ≤
      ∑ w : World k R m, (ask round (run ask (sim w) round)).length := by
  have setEq : Finset.univ.filter (roundHit ask round) =
      Finset.univ.filter (fun w : World k R m =>
        ∃ q ∈ ask round (run ask (sim w) round), hiddenHit round q w) := by
    ext w
    simp [roundHit]
  rw [setEq]
  have h := prefix_batch round (requested ask round)
  have req (w : World k R m) :
      requested ask round (key (known round) w) = ask round (run ask (sim w) round) :=
    requested_actual ask round w
  simpa only [req] using h

private def anyHit (ask : Rule (Cell k R m) ℚ) (rounds : ℕ) (w : World k R m) : Prop :=
  ∃ t < rounds, roundHit ask t w

private theorem total_charge (ask : Rule (Cell k R m) ℚ) (rounds : ℕ) :
    (Finset.univ.filter (anyHit ask rounds)).card * (R*m) ≤
      ∑ w : World k R m, queryCount (run ask (sim w) rounds) := by
  classical
  induction rounds with
  | zero => simp [anyHit,run,queryCount]
  | succ t ih =>
    have split : Finset.univ.filter (anyHit ask (t+1)) =
        Finset.univ.filter (anyHit ask t) ∪ Finset.univ.filter (roundHit ask t) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,anyHit]
      constructor
      · rintro ⟨j,hj,hh⟩
        by_cases e : j = t
        · exact Or.inr (e ▸ hh)
        · exact Or.inl ⟨j,by omega,hh⟩
      · rintro (⟨j,hj,hh⟩|hh)
        · exact ⟨j,by omega,hh⟩
        · exact ⟨t,by omega,hh⟩
    rw [split]
    calc
      _ ≤ _ := Nat.mul_le_mul_right (R*m) (Finset.card_union_le _ _)
      _ = _ := Nat.add_mul _ _ _
      _ ≤ _ := Nat.add_le_add ih (round_charge ask t)
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w _
        rw [queryCount_succ,Nat.add_comm]

private theorem discrepancy_hit (round : ℕ) (early : round < k+1)
    (w : World k R m) (q : Cell k R m) (b : Bool)
    (diff : sim w round q ≠ actual w b q) : hiddenHit round q w := by
  by_cases h : q.1.1.val ≤ round
  · have e := visible_agrees round early w w false b q (fun _ _ => rfl) h
    exact False.elim (diff (by simpa only [sim,if_pos (And.intro early h)] using e))
  · have zero : sim w round q = 0 := by simp [sim,h]
    exact ⟨early,Nat.lt_of_not_ge h,b,fun e => diff (zero.trans e.symm)⟩

/-- Charge the first discrepancy on the common simulated path, counting
the union of both true models' exceptions. The right-hand side is the
actual number of requests on each world, even for variable-length batches. -/
theorem real_conflicts (ask : Rule (Cell k R m) ℚ) (rounds : ℕ) (early : rounds ≤ k+1) :
    (Finset.univ.filter (fun w : World k R m =>
      Hit ask (sim w) (actual w false) (actual w true) rounds)).card * (R*m) ≤
      ∑ w : World k R m, queryCount (run ask (sim w) rounds) := by
  apply le_trans _ (total_charge ask rounds)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro w hw
  obtain ⟨_,t,ht,q,hq,diff⟩ := Finset.mem_filter.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,t,ht,q,hq,?_⟩
  rcases diff with d|d
  · exact discrepancy_hit t (lt_of_lt_of_le ht early) w q false d
  · exact discrepancy_hit t (lt_of_lt_of_le ht early) w q true d

theorem capped_conflicts (ask : Rule (Cell k R m) ℚ) (cap rounds : ℕ) (early : rounds ≤ k+1) :
    (Finset.univ.filter (fun w : World k R m =>
      Hit (capped ask cap) (sim w) (actual w false) (actual w true) rounds)).card * (R*m) ≤
      Fintype.card (World k R m) * cap := by
  apply (real_conflicts (capped ask cap) rounds early).trans
  simpa using (Finset.sum_le_sum (s:=Finset.univ)
    (fun (w : World k R m) _ => capped_budget ask cap (sim w) rounds))

end
end Endpoint14.OneDelayed
