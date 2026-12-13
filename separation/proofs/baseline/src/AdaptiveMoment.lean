import Bayes

/-! A fixed tape can choose a different next column and signed bias at every
node, or stop. No independence of terminal coordinates is assumed. -/
namespace Posterior
open Real Finset
noncomputable section

variable {n : ℕ}
abbrev State (n : ℕ) := Fin n → ℝ
def Good (W : State n) := ∀ j, Valid (W j)
def total (θ : ℝ) (W : State n) := ∑ j, pot θ (W j)
def next (W : State n) (j : Fin n) (b : ℝ) := Function.update W j (post (W j) b)

inductive Tree (n : ℕ) where
  | stop
  | ask (j : Fin n) (b : ℝ) (plus minus : Tree n)

inductive Safe (r : ℝ) : ℕ → Tree n → Prop where
  | stop {q : ℕ} : Safe r q .stop
  | ask {q : ℕ} {j : Fin n} {b : ℝ} {l m : Tree n}
      (hb : |b| ≤ r) (hl : Safe r q l) (hm : Safe r q m) : Safe r (q+1) (.ask j b l m)

/-- The two subtrees can depend on the observed sign. -/
def avg : Tree n → State n → (State n → ℝ) → ℝ
  | .stop,W,F => F W
  | .ask j b l m,W,F =>
    p (W j) b * avg l (next W j b) F + p (W j) (-b) * avg m (next W j (-b)) F

variable {r θ a b : ℝ} {W : State n} {t : Tree n} {q : ℕ}

theorem next_good (hW : Good W) (j : Fin n) (hb : |b| ≤ r) (hr : r ≤ 1/2) :
    Good (next W j b) := by
  intro k
  by_cases h : k = j
  · subst k
    simpa only [next, Function.update_self] using (kernel (hW j) hb hr).2.1
  · simpa only [next, Function.update_of_ne h] using hW k

theorem update (θ : ℝ) (W : State n) (j : Fin n) (b : ℝ) :
    total θ (next W j b) = total θ W + (pot θ (post (W j) b) - pot θ (W j)) := by
  have h : j ∈ (univ : Finset (Fin n)) := mem_univ _
  unfold total
  rw [← sum_erase_add _ (fun k => pot θ (next W j b k)) h,
      ← sum_erase_add _ (fun k => pot θ (W k)) h]
  have eq : ∑ k ∈ univ.erase j, pot θ (next W j b k) =
      ∑ k ∈ univ.erase j, pot θ (W k) := by
    apply sum_congr rfl
    intro k hk
    rw [next, Function.update_of_ne (mem_erase.mp hk).1]
  rw [eq,next,Function.update_self]
  ring

theorem normalized (h : Safe r q t) (hW : Good W) (hr : r ≤ 1/2) :
    avg t W (fun _ => 1) = 1 := by
  induction h generalizing W with
  | stop => rfl
  | @ask q j b l m hb _ _ il im =>
    rw [avg,il (next_good hW j hb hr),im (next_good hW j (b:=-b) (by rwa [abs_neg]) hr)]
    unfold p
    ring

/-- Propagates any terminal majorant through the adaptive stopping tree.
For a = 1, c = 0 this is the exponential potential bound. For
a = 64 r² it directly bounds the endpoint correction without Jensen. -/
theorem moment (h : Safe r q t) (hW : Good W) (hr : r ≤ 1/2)
    (hθ : 0 < θ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {F : State n → ℝ} {c : ℝ} (endpt : ∀ w, Good w → F w ≤ exp (c + a*total θ w)) :
    avg t W F ≤ exp (c + a*total θ W + (q:ℝ)*(a*(16*r^2*θ))) := by
  induction h generalizing W with
  | @stop q =>
    exact (endpt W hW).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  | @ask q j b l m hb _ _ il im =>
    have hb' : |-b| ≤ r := by rwa [abs_neg]
    have left := mul_le_mul_of_nonneg_left (il (next_good hW j hb hr)) (kernel (hW j) hb hr).1
    have right := mul_le_mul_of_nonneg_left (im (next_good hW j hb' hr)) (kernel (hW j) hb' hr).1
    rw [avg]
    refine (add_le_add left right).trans ?_
    let K := c + a*total θ W + (q:ℝ)*(a*(16*r^2*θ))
    have eq (x : ℝ) : exp (c + a*total θ (next W j x) + (q:ℝ)*(a*(16*r^2*θ))) =
        exp K * exp (a*(pot θ (post (W j) x) - pot θ (W j))) := by
      rw [update, ← Real.exp_add]
      unfold K
      congr 1
      ring
    rw [eq b,eq (-b),Nat.cast_succ]
    convert mul_le_mul_of_nonneg_left (step ha ha1 hθ (hW j) hb hr) (Real.exp_pos K).le using 1
    · ring
    · rw [← Real.exp_add]
      unfold K
      congr 1
      ring

theorem initial (θ : ℝ) (n : ℕ) : total θ (fun _ : Fin n => θ) = 0 := by
  simp [total,pot,phi]

theorem productMoment (h : Safe r q t) (hr : r ≤ 1/2) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    avg t (fun _ => θ) (fun w => exp (total θ w)) ≤ exp (16*r^2*q*θ) := by
  have hW : Good (fun _ : Fin n => θ) := fun _ => ⟨hθ.le,hθ1⟩
  have hi := moment h hW hr hθ (a:=1) zero_le_one le_rfl
    (F:=fun w => exp (total θ w)) (c:=0) (by intros; simp)
  rw [initial] at hi
  exact hi.trans_eq (by congr 1; ring)

#print axioms normalized
#print axioms moment
#print axioms productMoment
end
end Posterior

