import TightLineRule

/-! Block search followed by one explicit terminal-column read. -/
namespace Paper01.TightTerminalRead
open Adaptive TightPrefixSearch
noncomputable section
open scoped Classical
variable {L m : ℕ} {A : Type*} [NeZero m]

def rule (k R : ℕ) (test : ℕ → Word L m → A → Prop) : Rule (Word L m) A :=
  fun t hist => if t<R then TightPrefixSearch.rule k test t hist else
    [chosen test (R*k) hist]

theorem prior (k R : ℕ) (test : ℕ → Word L m → A → Prop)
    (oracle : ℕ → Word L m → A) {t : ℕ} (ht : t ≤ R) :
    run (rule k R test) oracle t = run (TightPrefixSearch.rule k test) oracle t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < R := by omega
    simp only [run,ih hlt.le]
    simp [rule,hlt]

theorem result (k R : ℕ) (enough : L ≤ R*k) (test : ℕ → Word L m → A → Prop)
    (read : Word L m → A) (secret : Word L m)
    (accurate : ∀ d w, test d w (read w) ↔ Agrees d w secret) :
    (run (rule k R test) (fun _ => read) (R+1)).head? = some [(secret,read secret)] := by
  simp only [run,List.head?_cons,Option.some.injEq]
  rw [prior k R test _ (le_refl R)]
  simp [rule,recover enough test read secret accurate]

theorem cost (k R : ℕ) (test : ℕ → Word L m → A → Prop)
    (oracle : ℕ → Word L m → A) :
    queryCount (run (rule k R test) oracle (R+1)) = R * m^k + 1 := by
  rw [queryCount_succ,prior k R test _ (le_refl R)]
  have h (t : ℕ) : queryCount (run (TightPrefixSearch.rule k test) oracle t) = t * m^k := by
    induction t with
    | zero => simp [run,queryCount]
    | succ t ih => rw [queryCount_succ,rule_cost,ih,Nat.succ_mul,Nat.add_comm]
  simp [rule,h,Nat.add_comm]

#print axioms result
#print axioms cost
end
end Paper01.TightTerminalRead
