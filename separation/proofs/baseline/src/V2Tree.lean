import V2Finite
import Policy

namespace Matched
open Finset Real
noncomputable section

def coin (p : ℝ) : Law Bool where
  wt b := if b then min 1 (max 0 p) else 1 - min 1 (max 0 p)
  nn b := by cases b <;> simp [sub_nonneg]
  norm := by simp

theorem coin_e {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) :
    (coin p).E f = p*f true + (1-p)*f false := by
  simp [Law.E,coin,min_eq_right hp',max_eq_right hp]

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Cell n → Bool
abbrev Marks (n : ℕ) := Fin n → Bool
abbrev Row (n : ℕ) := Fin n → ℝ

variable {n : ℕ}
def probBit (u : Row n) (a : Marks n) (c : Cell n) : ℝ :=
  (1+(if a c.2 then u c.1 else 0))/2
def bits (u : Row n) (a : Marks n) := Law.joint (fun c => coin (probBit u a c))
def marks (n : ℕ) (θ : ℝ) := Law.joint (fun _ : Fin n => coin θ)
def pay (θ : ℝ) (u : Row n) (f : Board n → ℝ) :=
  (marks n θ).E fun a => (bits u a).E f

inductive DT (n : ℕ) where
  | done (v : ℝ)
  | read (c : Cell n) (yes no : DT n)

inductive Ok : Finset (Cell n) → ℕ → DT n → Prop where
  | done {S q v} (h : |v| ≤ (1:ℝ)) : Ok S q (.done v)
  | read {S q c yes no} (h : c ∉ S)
      (l : Ok (insert c S) q yes) (r : Ok (insert c S) q no) :
      Ok S (q+1) (.read c yes no)

def eval : DT n → Board n → ℝ
  | .done v,_ => v
  | .read c l r,A => if A c then eval l A else eval r A

variable {S : Finset (Cell n)} {q : ℕ} {t : DT n}
theorem Ok.invariant (ok : Ok S q t) {c : Cell n} (hc : c ∈ S)
    (A : Board n) (b : Bool) : eval t (Function.update A c b) = eval t A := by
  induction ok with
  | done => rfl
  | @read S q j l r h _ _ ih ik =>
    have ne : j ≠ c := by rintro rfl; contradiction
    rw [eval,eval,Function.update_of_ne ne,ih (mem_insert_of_mem hc),ik (mem_insert_of_mem hc)]

theorem branch {u : Row n} (a : Marks n) {c : Cell n} {l r : DT n}
    (hl : Ok (insert c S) q l) (hr : Ok (insert c S) q r) (hc : |u c.1| ≤ 1) :
    (bits u a).E (eval (.read c l r)) =
      probBit u a c * (bits u a).E (eval l) + (1-probBit u a c) * (bits u a).E (eval r) := by
  have hv : 0 ≤ probBit u a c ∧ probBit u a c ≤ 1 := by
    obtain ⟨hn,hp⟩ := abs_le.mp hc
    unfold probBit; split <;> constructor <;> linarith
  unfold bits
  rw [Law.fresh _ c,← Law.smul,← Law.smul,← Law.add]
  congr 1
  funext A
  rw [coin_e hv.1 hv.2]
  simp only [eval,Function.update_self,if_true,Bool.false_eq_true,if_false,
    hl.invariant (mem_insert_self c S),hr.invariant (mem_insert_self c S)]

/-- Mark-conditional weight of a partial history. -/
def likelihood (a : Marks n) (d : ℝ) (R : Row n) := d * ∏ j, if a j then R j else 1

theorem stepLikelihood (a : Marks n) (d : ℝ) (R : Row n) (j : Fin n) (b : ℝ) :
    likelihood a (d/2) (Posterior.Records.move R j b) =
      likelihood a d R * ((1+(if a j then b else 0))/2) := by
  let f (X : Row n) (k : Fin n) := if a k then X k else 1
  have eq : ∏ k ∈ univ.erase j, f (Posterior.Records.move R j b) k =
      ∏ k ∈ univ.erase j, f R k := by
    apply prod_congr rfl
    intro k hk
    simp [f,Posterior.Records.move,(mem_erase.mp hk).1]
  change d/2 * (∏ k, f (Posterior.Records.move R j b) k) =
    d * (∏ k, f R k) * _
  rw [← prod_erase_mul _ (f (Posterior.Records.move R j b)) (mem_univ j),
      ← prod_erase_mul _ (f R) (mem_univ j),eq]
  cases ha : a j <;> simp [f,Posterior.Records.move,ha] <;> ring

#print axioms branch
#print axioms stepLikelihood
end
end Matched

