import Batch2Stop
import Batch2Tests
import Batch2Delayed

namespace Batch2.Clock
open Finset Real
open scoped Classical
noncomputable section
variable {Ω H I : Type} {F : ℕ → Ω → H} {d : Ω → ℕ → ℕ} {T B K : ℕ}

def tau (T B K : ℕ) (d : Ω → ℕ → ℕ) (b j : ℕ) (x : Ω) := slot T B K (d x) b j
def runSlot (T B K : ℕ) (d : Ω → ℕ → ℕ) (b j : ℕ) (x : Ω) :=
  tau T B K d b j x < start T B K (d x) (b+1)
def delayedSlot (T B K : ℕ) (d : Ω → ℕ → ℕ) (O : ℕ → Ω → ℝ)
    (b j : ℕ) (x : Ω) :=
  if runSlot T B K d b j x then 1-O (tau T B K d b j x) x else 0

theorem le_final (T B K : ℕ) (d : Ω → ℕ → ℕ) (b j : ℕ) (x : Ω) :
    tau T B K d b j x ≤ T :=
  (min_le_right _ _).trans (horizon _ _ _ _ _)
theorem live_lt {b j : ℕ} {x : Ω} (h : runSlot T B K d b j x) :
    tau T B K d b j x < T := lt_of_lt_of_le h (horizon _ _ _ _ _)
theorem active_step {b j : ℕ} {x : Ω} (h : runSlot T B K d b j x) :
    tau T B K d b (j+1) x = tau T B K d b j x+1 := by
  unfold runSlot tau slot at *
  omega

variable (a : Public F d)
include a

theorem agree_active (T B K b j : ℕ) {x y : Ω} {t : ℕ}
    (h : F t x = F t y) (le : tau T B K d b j x ≤ t) :
    runSlot T B K d b j x ↔ runSlot T B K d b j y := by
  have eq : tau T B K d b j x = tau T B K d b j y := slot_stop a T B K b j t x y h le
  unfold runSlot
  apply not_iff_not.mp
  simp only [not_lt]
  constructor
  · intro l
    have e := begin_stop a T B K (b+1) t x y h (l.trans le)
    dsimp only at e
    rw [← e,← eq]
    exact l
  · intro l
    have e := begin_stop a T B K (b+1) t y x h.symm (l.trans (eq ▸ le))
    dsimp only at e
    rw [← e,eq]
    exact l

theorem known_flag {O : ℕ → Ω → ℝ} (known : ∀ t < T, Known (F (t+1)) (O t))
    (B K b j : ℕ) : Known (atTime F (tau T B K d b (j+1))) (delayedSlot T B K d O b j) := by
  intro x y h
  let t := tau T B K d b (j+1) x
  have he : t = tau T B K d b (j+1) y := a.timed _ _ x y h
  have hx : F t x = F t y := by unfold atTime at h;rw [he];simpa only [← he] using h
  have prev : tau T B K d b j x ≤ t := slot_mono T B K (d x) b (Nat.le_succ j)
  have same := agree_active a T B K b j hx prev
  have he' : tau T B K d b j x = tau T B K d b j y :=
    slot_stop a T B K b j t x y hx prev
  unfold delayedSlot
  by_cases live : runSlot T B K d b j x
  · rw [if_pos live,if_pos (same.mp live),← he']
    have gt : tau T B K d b j x+1 = t := (active_step live).symm
    rw [known _ (live_lt live) x y (by rw [gt];exact hx)]
  · rw [if_neg live,if_neg (fun h => live (same.mpr h))]

theorem known_reveal {O : ℕ → Ω → ℝ} (known : ∀ t < T, Known (F (t+1)) (O t))
    {v : ℕ → Ω → I → ℝ}
    (shown : ∀ b x y, let t := start T B K (d x) (b+1)
      F t x = F t y → ∀ j < t, v j x = v j y)
    (b j : ℕ) (i : I) :
    Known (atTime F (tau T B K d b B)) (fun x => delayedSlot T B K d O b j x *
      v (tau T B K d b j x) x i) := by
  intro x y h
  simp only [atTime,tau,end_slot] at h
  have he := a.timed _ _ x y h
  rw [← he] at h
  have le : tau T B K d b j x ≤ start T B K (d x) (b+1) := min_le_right _ _
  have same := agree_active a T B K b j h le
  have he' : tau T B K d b j x = tau T B K d b j y :=
    slot_stop a T B K b j _ x y h le
  dsimp only [delayedSlot]
  by_cases live : runSlot T B K d b j x
  · rw [if_pos live,if_pos (same.mp live),← he',shown b x y h _ live,
      known _ (live_lt live) x y (a.nested _ _ live x y h)]
  · rw [if_neg live,if_neg (fun h => live (same.mpr h)),zero_mul,zero_mul]

variable [Fintype Ω] [Fintype I] {μ : Ω → ℝ} {X : Ω → I → ℝ} {Z : ℕ → Ω → I → ℝ}

theorem post_blocks (post : ∀ t ≤ T, Post μ X (F t) (Z t)) (B K : ℕ) :
    Blocks μ X (fun b j => atTime F (tau T B K d b j))
      (fun b j => atTime Z (tau T B K d b j)) B := by
  constructor
  · intro b
    exact ⟨fun j => sampled a (slot_stop a T B K b j) (le_final _ _ _ _ _ _) post,
      fun j k e => stopping_nested a (slot_stop a T B K b j)
        (fun x => slot_mono T B K (d x) b e)⟩
  · intro i j hij
    apply stopping_nested a (slot_stop a T B K i 0)
    intro x
    simp only [tau,begin_slot]
    exact mono T B K (d x) hij
  · intro b
    funext x
    simp only [atTime,tau,end_slot,begin_slot]

/-- Pre-step delay probabilities on a specified block, so the proposal
distribution is fixed by that block's starting history. -/
def Odds (μ : Ω → ℝ) (F : ℕ → Ω → H) (T B K : ℕ)
    (d : Ω → ℕ → ℕ) (O : ℕ → Ω → ℝ) (Z : ℕ → Ω → I → ℝ) : Prop :=
  ∀ b t, t < T → ∀ g : Ω → ℝ, Known (F t) g →
    (∀ x, g x ≠ 0 → start T B K (d x) b ≤ t ∧ t < start T B K (d x) (b+1)) →
    E μ (fun x => g x * (1-O t x)) =
    E μ (fun x => g x * rate (Z (start T B K (d x) b) x) (Z t x))

theorem reindex_odds (hμ : Prob μ) {O : ℕ → Ω → ℝ}
    (odds : Odds μ F T B K d O Z) (b j : ℕ) :
    E μ (delayedSlot T B K d O b j) ≤
    E μ (fun x => rate (atTime Z (tau T B K d b 0) x) (atTime Z (tau T B K d b j) x)) := by
  let s := tau T B K d b j
  let g := fun (t : ℕ) (x : Ω) => if s x=t ∧ runSlot T B K d b j x then (1:ℝ) else 0
  have kn (t : ℕ) : Known (F t) (g t) := by
    intro x y he
    by_cases e : s x = t
    · have e' : s x = s y := slot_stop a T B K b j t x y he e.le
      simp only [g,← e',agree_active a T B K b j he e.le]
    · have e' : s y ≠ t := fun w => e ((slot_stop a T B K b j t y x he.symm w.le).symm.trans w)
      simp [g,e,e']
  have within (t : ℕ) (x : Ω) (h : g t x ≠ 0) :
      start T B K (d x) b ≤ t ∧ t < start T B K (d x) (b+1) := by
    unfold g at h
    split at h
    · rename_i e
      rw [← e.1]
      exact ⟨le_min (Nat.le_add_right _ _) (mono _ _ _ _ (Nat.le_succ _)),e.2⟩
    · contradiction
  have collapse (u : ℕ → Ω → ℝ) (x : Ω) :
      (∑ t ∈ range T, g t x * u t x) = if runSlot T B K d b j x then u (s x) x else 0 := by
    by_cases h : runSlot T B K d b j x
    · have l : s x < T := live_lt h
      simp [g,h,ite_mul,l]
    · simp [g,h]
  let r := fun (t : ℕ) x => rate (Z (start T B K (d x) b) x) (Z t x)
  calc
    _ = E μ (fun x => ∑ t ∈ range T, g t x * (1-O t x)) := by
      apply congrArg (E μ)
      funext x
      exact (collapse (fun t x => 1-O t x) x).symm
    _ = E μ (fun x => ∑ t ∈ range T, g t x * r t x) := by
      rw [E_range,E_range]
      exact sum_congr rfl fun t ht => odds b t (mem_range.mp ht) _ (kn t) (within t)
    _ ≤ _ := by
      apply E_mono hμ
      intro x
      rw [collapse r]
      simp only [atTime,tau,begin_slot]
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => le_max_right _ _

#print axioms post_blocks
#print axioms known_reveal
#print axioms reindex_odds
end
end Batch2.Clock

