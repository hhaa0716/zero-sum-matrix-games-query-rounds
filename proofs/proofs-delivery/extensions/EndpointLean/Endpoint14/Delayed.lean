import Endpoint14.PrefixCount
import Endpoint14.PublicRows
import AdaptiveTranscript

namespace Endpoint14.Delayed

open PrefixCount AddressBridge TreeWeights WordFamily Paper01.FrontFiber Paper01.Adaptive
open scoped Classical

noncomputable section

variable {a k R m : ℕ}

local instance (priority := high) : DecidableEq (Index a k) :=
  fun x y => Classical.propDecidable (x = y)

abbrev Key (a k R m : ℕ) := (j : Index a k) → Option (alphabet R m j)

def inputKey (round : ℕ) (w : World a k R m) : Key a k R m := key (known round) w

def future (round : ℕ) (q : Slot a k m R) : Prop :=
  match q.1 with
  | .inr (.inr (t,_)) => round < t.val+1
  | _ => False

/-- The reply is computed from the prefix disclosed after the batch was
chosen. Unrevealed buckets reply zero; any representative of the disclosed
prefix supplies the answer on all other addresses. -/
def readPrefix (round : ℕ) (z : Key a k R m) (q : Slot a k m R) : ℚ :=
  if future round q then 0 else
    if hv : ∃ v, inputKey (a:=a) (k:=k) (R:=R) (m:=m) (round+1) v = z then
      actual (Classical.choose hv) true q else 0

def sim (w : World a k R m) (round : ℕ) (q : Slot a k m R) : ℚ :=
  readPrefix round (inputKey (round+1) w) q

theorem key_mono {s t : ℕ} (le : s ≤ t) (w v : World a k R m)
    (eq : inputKey t w = inputKey t v) : inputKey s w = inputKey s v := by
  apply key_eq.mpr
  intro j hj
  apply (key_eq.mp eq) j
  have hs := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le hs le⟩

/-- An arbitrary rule, after fixing its tape, has the same entire
simulated history on worlds with identical pre-batch prefixes. -/
theorem history_congr (ask : Rule (Slot a k m R) ℚ) (w v : World a k R m)
    (t : ℕ) (eq : inputKey t w = inputKey t v) :
    run ask (sim w) t = run ask (sim v) t := by
  apply run_eq_on_simulated_queries
  intro i hi q _
  exact congrArg (fun z => readPrefix i z q) (key_mono (by omega) w v eq)

def requested (ask : Rule (Slot a k m R) ℚ) (round : ℕ) (z : Key a k R m) :
    List (Slot a k m R) :=
  if hv : ∃ w, inputKey round w = z then
    ask round (run ask (sim (Classical.choose hv)) round) else []

theorem requested_actual (ask : Rule (Slot a k m R) ℚ) (round : ℕ) (w : World a k R m) :
    requested ask round (inputKey round w) = ask round (run ask (sim w) round) := by
  have ex : ∃ v, inputKey round v = inputKey round w := ⟨w,rfl⟩
  rw [requested, dif_pos ex]
  rw [history_congr ask _ w round (Classical.choose_spec ex)]

def roundHit (ask : Rule (Slot a k m R) ℚ) (round : ℕ) (w : World a k R m) : Prop :=
  ∃ q ∈ ask round (run ask (sim w) round), hiddenHit round q w

theorem round_charge (ask : Rule (Slot a k m R) ℚ) (round : ℕ) :
    (Finset.univ.filter (roundHit ask round)).card * (R*m) ≤
      ∑ w : World a k R m, (ask round (run ask (sim w) round)).length := by
  have form : Finset.univ.filter (roundHit ask round) =
      Finset.univ.filter (fun w : World a k R m =>
        ∃ q ∈ ask round (run ask (sim w) round), hiddenHit round q w) := by
    ext w
    simp [roundHit]
  rw [form]
  have h := prefix_batch round (requested ask round)
  have req (w : World a k R m) :
      requested ask round (key (known round) w) = ask round (run ask (sim w) round) :=
    requested_actual ask round w
  simpa only [req] using h

def anyHit (ask : Rule (Slot a k m R) ℚ) (rounds : ℕ) (w : World a k R m) : Prop :=
  ∃ t < rounds, roundHit ask t w

theorem total_charge (ask : Rule (Slot a k m R) ℚ) (rounds : ℕ) :
    (Finset.univ.filter (anyHit ask rounds)).card * (R*m) ≤
      ∑ w : World a k R m, queryCount (run ask (sim w) rounds) := by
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

theorem visible_agrees (round : ℕ) (early : round < 2^a*(k+1))
    (w v : World a k R m) (b b' : Bool) (q : Slot a k m R)
    (eq : inputKey (round+1) w = inputKey (round+1) v) (visible : ¬ future round q) :
    actual w b q = actual v b' q := by
  have same := key_eq.mp eq
  have first : secret w 0 0 = secret v 0 0 := by
    apply same (.inr (0,0))
    simp [known]
  rcases q with ⟨n | (g | ⟨t,u⟩),c⟩
  · exact public_dictionary_agrees b b' _ _ _ _ (.inl n) c first
  · exact public_dictionary_agrees b b' _ _ _ _ (.inr g) c first
  · have ht : t.val+1 ≤ round := Nat.le_of_not_gt visible
    apply revealed_bucket_agrees b b' _ _ _ _ t u c (lt_of_le_of_lt ht early)
    · apply same (.inl t)
      simp [known]
      omega
    · intro p d h
      apply same (.inr (p,d))
      simp [known]
      omega

/-- If the simulator and either real dictionary board answer differently,
the query necessarily hits a nonzero entry in an unrevealed bucket. -/
theorem discrepancy_hit (round : ℕ) (early : round < 2^a*(k+1))
    (w : World a k R m) (q : Slot a k m R) (b : Bool)
    (diff : sim w round q ≠ actual w b q) : hiddenHit round q w := by
  by_cases f : future round q
  · have zero : sim w round q = 0 := by simp [sim,readPrefix,f]
    have nz : actual w b q ≠ 0 := fun eq => diff (zero.trans eq.symm)
    rcases q with ⟨n | (g | ⟨t,u⟩),c⟩
    · exact False.elim f
    · exact False.elim f
    · exact ⟨f,b,nz⟩
  · have ex : ∃ v, inputKey (round+1) v = inputKey (round+1) w := ⟨w,rfl⟩
    apply False.elim
    apply diff
    simpa only [sim,readPrefix,if_neg f,dif_pos ex] using
      visible_agrees round early (Classical.choose ex) w true b q (Classical.choose_spec ex) f

/-- Full conflict count for the two concrete placed logical boards and an
arbitrary adaptive rule, on the unconditioned product of slots and letters. -/
theorem real_conflicts (ask : Rule (Slot a k m R) ℚ) (rounds : ℕ)
    (early : rounds ≤ 2^a*(k+1)) :
    (Finset.univ.filter (fun w : World a k R m =>
      Hit ask (sim w) (actual w false) (actual w true) rounds)).card * (R*m) ≤
      ∑ w : World a k R m, queryCount (run ask (sim w) rounds) := by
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

theorem capped_conflicts (ask : Rule (Slot a k m R) ℚ) (cap rounds : ℕ)
    (early : rounds ≤ 2^a*(k+1)) :
    (Finset.univ.filter (fun w : World a k R m =>
      Hit (capped ask cap) (sim w) (actual w false) (actual w true) rounds)).card * (R*m) ≤
      Fintype.card (World a k R m) * cap := by
  apply (real_conflicts (capped ask cap) rounds early).trans
  simpa using (Finset.sum_le_sum (s:=Finset.univ)
    (fun (w : World a k R m) _ => capped_budget ask cap (sim w) rounds))

end
end Endpoint14.Delayed
