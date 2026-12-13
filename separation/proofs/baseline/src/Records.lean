import Endpoint

/-! Fixed-tape binary transcript trees. Each branch halves the fair sign
mass and multiplies the chosen column's marked likelihood. Leaves have
arbitrary labels and early stopping is allowed. -/
namespace Posterior.Records
open Finset
noncomputable section

variable {n : ℕ} {θ r b d : ℝ} {R : State n} {τ : Type} [DecidableEq τ]

def z (θ x : ℝ) := 1-θ+θ*x
def w (θ x : ℝ) := θ*x / z θ x
def law (θ : ℝ) (R : State n) := fun j => w θ (R j)
def mass (θ d : ℝ) (R : State n) := d * ∏ j, z θ (R j)
def move (R : State n) (j : Fin n) (b : ℝ) := Function.update R j (R j*(1+b))

theorem valid (hθ : 0 < θ) (hθ1 : θ < 1) {x : ℝ} (hx : 0 ≤ x) :
    0 < z θ x ∧ Valid (w θ x) := by
  have h : 0 < z θ x := add_pos_of_pos_of_nonneg (sub_pos.mpr hθ1) (by positivity)
  exact ⟨h,div_nonneg (by positivity) h.le,(div_le_iff₀ h).mpr (by unfold z;linarith)⟩

theorem splitZ (θ x b : ℝ) (hz : 0 < z θ x) :
    z θ (x*(1+b)) = z θ x * (1+w θ x*b) := by
  unfold w
  field_simp
  unfold z
  ring

theorem splitW (θ x b : ℝ) (hz : 0 < z θ x) :
    w θ (x*(1+b)) = post (w θ x) b := by
  change θ*(x*(1+b)) / z θ (x*(1+b)) = _
  rw [splitZ θ x b hz,div_mul_eq_div_div]
  unfold post w
  ring

theorem splitLaw (hθ : 0 < θ) (hθ1 : θ < 1) (hR : ∀ j, 0 ≤ R j)
    (j : Fin n) (b : ℝ) :
    law θ (move R j b) = next (law θ R) j b := by
  funext k
  by_cases e : k = j
  · subst k
    simp only [law,move,next,Function.update_self]
    exact splitW θ _ _ (valid hθ hθ1 (hR j)).1
  · simp [law,move,next,e]

theorem splitMass (hθ : 0 < θ) (hθ1 : θ < 1) (hR : ∀ j, 0 ≤ R j)
    (j : Fin n) (b d : ℝ) :
    mass θ (d/2) (move R j b) = mass θ d R * p (law θ R j) b := by
  have eq : ∏ k ∈ univ.erase j, z θ (move R j b k) = ∏ k ∈ univ.erase j, z θ (R k) := by
    apply prod_congr rfl
    intro k hk
    rw [move, Function.update_of_ne (mem_erase.mp hk).1]
  unfold mass
  rw [← prod_erase_mul _ (fun k => z θ (move R j b k)) (mem_univ j),
    ← prod_erase_mul _ (fun k => z θ (R k)) (mem_univ j),eq,move,Function.update_self,
    splitZ θ _ _ (valid hθ hθ1 (hR j)).1]
  unfold p law
  ring

/-- A complete transcript has a fair-sign mass d and per-column products Y.
No selected row is erased from the path or rerun. -/
inductive Run (d : τ → ℝ) (Y : τ → State n) (r : ℝ) :
    ℕ → ℝ → State n → Finset τ → Tree n → Prop where
  | leaf {q : ℕ} {x : τ} : Run d Y r q (d x) (Y x) {x} .stop
  | read {q : ℕ} {a : ℝ} {X : State n} {S T : Finset τ} {j : Fin n}
      {b : ℝ} {l m : Tree n} (hb : |b| ≤ r) (dis : Disjoint S T)
      (left : Run d Y r q (a/2) (move X j b) S l)
      (right : Run d Y r q (a/2) (move X j (-b)) T m) :
      Run d Y r (q+1) a X (S ∪ T) (.ask j b l m)

variable {D : τ → ℝ} {Y : τ → State n} {q : ℕ} {T : Finset τ} {t : Tree n}

theorem Run.safe (h : Run D Y r q d R T t) : Safe r q t := by
  induction h with
  | leaf => exact .stop
  | read hb _ _ _ il im => exact .ask hb il im

theorem move_nn (hR : ∀ j, 0 ≤ R j) (j : Fin n) (hb : |b| ≤ r) (hr : r ≤ 1/2) :
    ∀ k, 0 ≤ move R j b k := by
  intro k
  by_cases e : k = j
  · subst k
    rw [move,Function.update_self]
    exact mul_nonneg (hR _) (by linarith [(abs_le.mp hb).1])
  · simpa only [move, Function.update_of_ne e] using hR k

theorem Run.integrate (h : Run D Y r q d R T t) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hr : r ≤ 1/2) (hR : ∀ j, 0 ≤ R j) (F : State n → ℝ) :
    ∑ x ∈ T, mass θ (D x) (Y x) * F (law θ (Y x)) =
      mass θ d R * avg t (law θ R) F := by
  induction h with
  | leaf => simp [avg]
  | @read q a X S T j b l m hb dis _ _ il im =>
    rw [sum_union dis,il (move_nn hR j hb hr),
      im (move_nn hR j (b:=-b) (by rwa [abs_neg]) hr),splitMass hθ hθ1 hR,
      splitMass hθ hθ1 hR,splitLaw hθ hθ1 hR,splitLaw hθ hθ1 hR,avg]
    ring

theorem start (h : Run D Y r q 1 (fun _ => 1) T t)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hr : r ≤ 1/2) (F : State n → ℝ) :
    ∑ x ∈ T, mass θ (D x) (Y x) * F (law θ (Y x)) =
      avg t (fun _ => θ) F := by
  have e : z θ 1 = 1 := by unfold z;ring
  have l : law θ (fun _ : Fin n => 1) = fun _ => θ := by
    funext; simp [law,w,e]
  rw [h.integrate hθ hθ1 hr (fun _ => zero_le_one),l]
  simp [mass,e]

#print axioms splitMass
#print axioms Run.integrate
#print axioms start
end
end Posterior.Records

