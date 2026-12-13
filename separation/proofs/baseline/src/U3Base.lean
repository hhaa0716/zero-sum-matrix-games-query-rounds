import T4Upper

/-! A screened label. Only on, w and the estimated reflected gain r
participate in the visible state. All other coordinates are ghost fields. -/
namespace Thin
noncomputable section
structure View where
  on : Bool
  w : ℝ
  r : ℝ

structure State where
  on : Bool
  hot : Bool
  b : ℝ
  w : ℝ
  e : ℝ
  d : ℝ
  total : ℝ
  r : ℝ

def State.seen (x : State) : View := ⟨x.on,x.w,x.r⟩
def init (a : Bool) : State := ⟨a,false,0,1,0,0,0,0⟩
def estimate (p g : ℝ) (z : Bool) := if z then g/p else 0
def step (p η H : ℝ) (x : State) (g : ℝ) (z : Bool) : State :=
  let b := max 0 (x.b+g)
  let f := estimate p g z
  let r := max 0 (x.r+f)
  { on := x.on || decide (2*H < r)
    hot := x.hot || decide (H < b)
    b := b
    w := if x.on then max 1 (x.w*(1+η*g)) else 1
    e := if x.on then x.e else max 0 (x.e+(f-g))
    d := if x.hot && !x.on then max 0 (x.d-(f-g)) else x.d
    total := x.total+g
    r := r }

inductive Valid (p η H : ℝ) (a : Bool) : ℕ → State → Prop where
  | init : Valid p η H a 0 (Thin.init a)
  | step {t x g} (h : Valid p η H a t x) (hg : |g|≤1) (z : Bool) :
      Valid p η H a (t+1) (Thin.step p η H x g z)

variable {p η H g f : ℝ} {x y : State} {a z : Bool} {t : ℕ}
theorem valid_init (p η H : ℝ) (a : Bool) : Valid p η H a 0 (init a) := .init
theorem valid_step (h : Valid p η H a t x) (hg : |g|≤1) (z : Bool) :
    Valid p η H a (t+1) (step p η H x g z) := .step h hg z
theorem seen_on (h : x.seen=y.seen) : x.on=y.on := congrArg View.on h
theorem seen_w (h : x.seen=y.seen) : x.w=y.w := congrArg View.w h
theorem seen_next (h : x.seen=y.seen) (hg : x.on=true ∨ z=true → g=f) :
    (step p η H x g z).seen=(step p η H y f z).seen := by
  have hr : x.r=y.r := congrArg View.r h
  have ho := seen_on h
  have hw := seen_w h
  by_cases e : x.on=true ∨ z=true
  · rw [hg e]
    simp only [State.seen,step,hr,ho,hw]
  have hx : x.on = false := by simpa using (not_or.mp e).1
  have hz : z = false := by simpa using (not_or.mp e).2
  simp [State.seen,step,estimate,← ho,hx,hz,hr]
theorem b_next (p η H : ℝ) (x : State) (g : ℝ) (z : Bool) :
    (step p η H x g z).b=max 0 (x.b+g) := rfl
theorem total_next (p η H : ℝ) (x : State) (g : ℝ) (z : Bool) :
    (step p η H x g z).total=x.total+g := rfl
theorem hot_init (a : Bool) : (init a).hot=false := rfl
theorem hot_next (hc : x.hot=false) (hn : (step p η H x g z).hot=true) :
    H<(step p η H x g z).b := by simpa [step,hc] using hn
theorem on_mono (h : x.on=true) : (step p η H x g z).on=true := by simp [step,h]
theorem hot_mono (h : x.hot=true) : (step p η H x g z).hot=true := by simp [step,h]
theorem w_ge (h : Valid p η H a t x) : 1 ≤ x.w := by
  cases h with
  | init => exact le_rfl
  | step _ _ _ => simp [step];split <;> simp

#print axioms w_ge
#print axioms hot_next
#print axioms seen_next
end
end Thin