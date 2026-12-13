import OneRow

namespace Posterior.Records
open Finset Real
noncomputable section

variable {n : ℕ} {θ r x : ℝ} {τ κ : Type} [DecidableEq τ]

/-- The mark vector consists of independent Bernoulli variables. -/
def markMixture (θ d : ℝ) (R : State n) :=
  ∑ a : Fin n → Bool, (∏ j, if a j then θ else 1-θ) *
    (d * ∏ j, if a j then R j else 1)

theorem sumMarks (θ d : ℝ) (R : State n) : markMixture θ d R = mass θ d R := by
  let f (j : Fin n) (v : Bool) := (if v then θ else 1-θ) * (if v then R j else 1)
  have he (j : Fin n) : z θ (R j) = ∑ v, f j v := by
    simp [f,z,add_comm]
  have pr : ∏ j, z θ (R j) = ∏ j, ∑ v, f j v := prod_congr rfl (fun j _ => he j)
  unfold markMixture mass
  rw [pr,Fintype.prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  unfold f
  rw [prod_mul_distrib]
  ring

/-- A common tree for all choices of the target row bias. At a leaf, D is
the fair-sign mass, Y the other-row products, U the recorded signs in the
target row (zero when absent). All subtrees and all future choices may
depend on each fresh sign. A target coordinate can be read at most once. -/
inductive Policy (D : τ → ℝ) (Y U : τ → State n) (r : ℝ) :
    ℕ → ℝ → State n → State n → Finset τ → Prop where
  | leaf {q : ℕ} {a : τ} : Policy D Y U r q (D a) (Y a) (U a) {a}
  | other {q : ℕ} {d : ℝ} {R σ : State n} {S T : Finset τ} {j : Fin n}
      {b : ℝ} (hb : |b| ≤ r) (dis : Disjoint S T)
      (left : Policy D Y U r q (d/2) (move R j b) σ S)
      (right : Policy D Y U r q (d/2) (move R j (-b)) σ T) :
      Policy D Y U r (q+1) d R σ (S ∪ T)
  | target {q : ℕ} {d : ℝ} {R σ : State n} {S T : Finset τ} {j : Fin n}
      (fresh : σ j = 0) (dis : Disjoint S T)
      (left : Policy D Y U r q (d/2) R (Function.update σ j 1) S)
      (right : Policy D Y U r q (d/2) R (Function.update σ j (-1)) T) :
      Policy D Y U r (q+1) d R σ (S ∪ T)

variable {D : τ → ℝ} {Y U : τ → State n} {N : ℕ} {T : Finset τ}
    {d : ℝ} {R σ : State n}

theorem otherMove (R σ : State n) (j : Fin n) (x b : ℝ) :
    replaceRow (move R j b) σ x = move (replaceRow R σ x) j b := by
  funext k
  by_cases e : k=j
  · subst k
    simp only [replaceRow,move,Function.update_self]
    ring
  · simp [move,replaceRow,e]

theorem targetMove (R σ : State n) (j : Fin n) (x u : ℝ) (fresh : σ j = 0) :
    replaceRow R (Function.update σ j u) x = move (replaceRow R σ x) j (x*u) := by
  funext k
  by_cases e : k=j
  · subst k; simp [move,replaceRow,fresh]
  · simp [move,replaceRow,e]

theorem Policy.realize (h : Policy D Y U r N d R σ T) (hx : |x| ≤ r) :
    ∃ t, Run D (fun a => replaceRow (Y a) (U a) x) r N d (replaceRow R σ x) T t := by
  induction h with
  | leaf => exact ⟨_,.leaf⟩
  | other hb dis _ _ il im =>
    obtain ⟨l,hl⟩ := il
    obtain ⟨m,hm⟩ := im
    rw [otherMove] at hl hm
    exact ⟨_,.read hb dis hl hm⟩
  | @target _ _ R σ _ _ j fresh dis _ _ il im =>
    obtain ⟨l,hl⟩ := il
    obtain ⟨m,hm⟩ := im
    rw [targetMove R σ j _ _ fresh,mul_one] at hl
    rw [targetMove R σ j _ _ fresh,mul_neg_one] at hm
    exact ⟨_,.read hx dis hl hm⟩

theorem signs (hσ : ∀ j, |σ j| ≤ 1) (j : Fin n) {v : ℝ} (hv : |v| ≤ 1) :
    ∀ k, |Function.update σ j v k| ≤ 1 := by
  intro k
  by_cases e : k=j
  · subst k; simpa using hv
  · simpa only [Function.update_of_ne e] using hσ k

theorem Policy.bounds (h : Policy D Y U r N d R σ T) (hr : r ≤ 1/2) (hd : 0 ≤ d)
    (hR : ∀ j, 0 ≤ R j) (hσ : ∀ j, |σ j| ≤ 1) :
    ∀ a ∈ T, 0 ≤ D a ∧ (∀ j, 0 ≤ Y a j) ∧ ∀ j, |U a j| ≤ 1 := by
  induction h with
  | leaf =>
    intro b hb
    rw [mem_singleton] at hb
    subst b
    exact ⟨hd,hR,hσ⟩
  | @other _ _ _ _ _ _ j b hb _ _ _ il im =>
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact il (by positivity) (move_nn hR j hb hr) hσ a ha
    · exact im (by positivity) (move_nn hR j (b:=-b) (by rwa [abs_neg]) hr) hσ a ha
  | @target _ _ _ _ _ _ j _ _ _ _ il im =>
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact il (by positivity) hR (signs hσ j (by norm_num)) a ha
    · exact im (by positivity) hR (signs hσ j (by norm_num)) a ha

abbrev Experiment (D : τ → ℝ) (Y U : τ → State n) (r : ℝ) (N : ℕ) (T : Finset τ) :=
  Policy D Y U r N 1 (fun _ => 1) (fun _ => 0) T

def prob (D : τ → ℝ) (Y U : τ → State n) (θ x : ℝ) (a : τ) :=
  markMixture θ (D a) (replaceRow (Y a) (U a) x)

theorem instantiate (h : Experiment D Y U r N T) (hx : |x| ≤ r) :
    ∃ t, Run D (fun a => replaceRow (Y a) (U a) x) r N 1 (fun _ => 1) T t := by
  have hr := h.realize hx
  rw [show replaceRow (fun _ : Fin n => 1) (fun _ => 0) x = fun _ => 1 by
    funext; simp [replaceRow]] at hr
  exact hr

theorem sumProb (h : Experiment D Y U r N T) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hr : r ≤ 1/2) (hx : |x| ≤ r) : ∑ a ∈ T, prob D Y U θ x a = 1 := by
  obtain ⟨t,ht⟩ := instantiate h hx
  have e := (start ht hθ hθ1 hr (fun _ => 1)).trans
    (normalized ht.safe (fun _ => ⟨hθ.le,hθ1.le⟩) hr)
  simpa only [prob,sumMarks,mul_one] using e

/-- One-row replacement, with the same adaptive algorithm in both laws.
Only numerical parameters, a legal decision tree, and the two matching
finite priors are inputs. No probability or norm estimates are assumed. -/
theorem policy_l1 (h : Experiment D Y U r N T) (X : Finset κ) (b p q : κ → ℝ) (L : ℕ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hb : ∀ x ∈ X, |b x| ≤ r/2)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (mp : ∑ x ∈ X, p x = 1) (mq : ∑ x ∈ X, q x = 1)
    (mom : ∀ k ≤ L, ∑ x ∈ X, p x * (b x)^k = ∑ x ∈ X, q x * (b x)^k)
    (scale : exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n) :
    (∑ a ∈ T, |(∑ i ∈ X, p i * prob D Y U θ (b i) a) -
                ∑ i ∈ X, q i * prob D Y U θ (b i) a|) ≤ 4*n*(1/2:ℝ)^L := by
  have aux := h.bounds (by linarith) zero_le_one (fun _ => zero_le_one) (fun _ => by norm_num)
  simp only [prob,sumMarks]
  exact oneRow X b p q L hθ hθ1 hr hr' hb hp hq mp mq mom
    (fun a ha => (aux a ha).1) (fun a ha => (aux a ha).2.1) (fun a ha => (aux a ha).2.2)
    (fun _ hx => instantiate h hx.le) scale

#print axioms sumMarks
#print axioms Policy.realize
#print axioms sumProb
#print axioms policy_l1
end
end Posterior.Records

