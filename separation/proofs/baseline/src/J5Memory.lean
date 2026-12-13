import J5Lemma
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}


/-- A controller may maintain an arbitrary private state, including its own past reads.
Its per-stage budgets need not be specified. The engine charges exactly its actual reads
to an external ledger. A fixed random tape is part of the initial state. -/
structure Controller (n T K : ℕ) (σ : Type) where
  init : σ
  delay : ℕ → ℕ
  call : ∀ j : Fin T, (Fin T → Entry n K) → Cash T K → σ → Direct.Plan n (delay j.val) (Reply n × σ)

namespace Controller
variable {σ : Type} (S : Controller n T K σ)
abbrev Log (n T K : ℕ) := Fin T → Entry n K
def journal (T : ℕ) (x : Page n K) : Log n T K := fun i => x.book i.val

def trim (L : Log n T K) (j : Fin T) : Key n T K :=
  (j,fun i => if i.val ≤ j.val then L i else L j)

def askAt (A : Board n) (L : Log n T K) (j : Fin T) (v : σ) :=
  S.call j (trim L j).2 (wages A (j.val+1) L) v

def history (A : Board n) (L : Log n T K) : ℕ → σ × ℕ
  | 0 => (S.init,0)
  | t+1 =>
    let d := history A L t
    if h : t<T then
      let R := askAt S A L ⟨t,h⟩ d.1
      ((R.out A).2,d.2+Direct.paid R.ask A (S.delay t))
    else d

def state (A : Board n) (x : Page n K) := (history S A (journal T x) x.done).1
def spent (A : Board n) (x : Page n K) := (history S A (journal T x) x.done).2

def scenario (J : ℕ) (A : Board n) : World n J T K :=
  (grid J A,fun k => ((askAt S A k.2 k.1 (history S A k.2 k.1.val).1).out A).1)

theorem previous (A : Board n) (L R : Log n T K)
    (same : ∀ i : Fin T, i.val<t → L i=R i) : history S A L t = history S A R t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih (fun _ l => same _ (Nat.lt_succ_of_lt l))
    rw [history,history,e]
    by_cases h : t<T
    · let j : Fin T := ⟨t,h⟩
      have eq : trim L j = trim R j := by
        refine Prod.ext rfl ?_
        funext i
        have ej : L j = R j := same j (Nat.lt_succ_self _)
        simp only [trim,ej]
        by_cases l : i.val ≤ j.val
        · simp only [if_pos l,same i (Nat.lt_succ_of_le l)]
        · simp only [if_neg l]
      have val : wages A (t+1) L = wages A (t+1) R := by
        funext i
        by_cases l : i.val < t+1
        · simp only [wages,if_pos l,same i l]
        · simp only [wages,if_neg l]
      simp only [dif_pos h,askAt,val]
      change trim L ⟨t,h⟩ = trim R ⟨t,h⟩ at eq
      simp only [eq]
    · simp only [dif_neg h]

variable (x : Page n K) (y : Result n K) (ht : t<T)

theorem past (A : Board n) :
    history S A (key x y ht).2 t = history S A (journal T x) t := by
  apply previous
  intro j hj
  exact Function.update_of_ne hj.ne _ _

theorem advance_history (h : x.done=t) (A : Board n) (r : Reply n) :
    history S A (journal T (advance x y r t)) (t+1) =
      let R := askAt S A (key x y ht).2 ⟨t,ht⟩ (state S A x)
      ((R.out A).2,spent S A x + Direct.paid R.ask A (S.delay t)) := by
  change history S A (key x y ht).2 (t+1) = _
  rw [history]
  simp only [dif_pos ht,past S x y ht,state,spent,h]

#print axioms advance_history
end Controller
end
end Review.Engine.Paired