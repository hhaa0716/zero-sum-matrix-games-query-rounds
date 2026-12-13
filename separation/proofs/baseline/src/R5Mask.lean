import R5Cross

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}
variable {r z k t j : ℕ} {d : ℝ}
abbrev Mask (n : ℕ) := Cell n → Prop

def law (p : ℝ) (P : Mask n) := Law.joint (fun c => coin (if P c then 1 else p))

def maskCount (V : Mask n) (U : Finset (Cell n)) := (U.filter V).card

def touch (V : Mask n) (x : Hist n) := ∃ c ∈ addresses x, V c

def weight (p : ℝ) (P Q : Mask n) (U : Finset (Cell n)) (A : Board n) :=
  ∏ c ∈ U, if Q c ∧ ¬ P c then mult p (A c) else 1

theorem weight_E (hp : 0<p) (hu : p≤1) (P Q : Mask n) (e : ∀ c, P c → Q c)
    (ask : RuleB n) (k : ℕ) (f : Hist n → ℝ) :
    (law p Q).E (fun A => f (history ask k A)) =
    (law p P).E (fun A => weight p P Q (addresses (history ask k A)) A * f (history ask k A)) := by
  refine (history_cyl ask k).ratio (fun c => coin (if P c then 1 else p))
    (fun c => coin (if Q c then 1 else p))
    (fun c b => if Q c ∧ ¬ P c then mult p b else 1) ?_ f
  intro c b
  by_cases h : P c
  · simp [h,e c h]
  by_cases g : Q c
  · simpa [h,g] using coin_bias hp hu b
  simp [h,g]

theorem weight_le (hp : 0<p) (hu : p≤1) (P Q V : Mask n)
    (e : ∀ c, Q c → ¬P c → V c) (U : Finset (Cell n)) (A : Board n) :
    weight p P Q U A ≤ p⁻¹ ^ maskCount V U := by
  unfold weight maskCount
  rw [←prod_const,prod_filter]
  apply prod_le_prod
  · intro c _
    unfold mult;split_ifs <;> positivity
  · intro c _
    have h := (one_le_inv₀ hp).mpr hu
    have a := e c
    unfold mult
    split_ifs <;> first | solve | positivity | linarith | tauto

/-- On the event of never reading a changed cell the transcript laws
agree exactly, including the probability of the event itself. -/
theorem nohit (hp : 0<p) (hu : p≤1) (P Q V : Mask n)
    (e : ∀ c, P c → Q c) (g : ∀ c, Q c → ¬P c → V c)
    (ask : RuleB n) (t : ℕ) (f : Hist n → ℝ) :
    (law p P).E (fun A => f (history ask t A) * flag (¬touch V (history ask t A))) =
    (law p Q).E (fun A => f (history ask t A) * flag (¬touch V (history ask t A))) := by
  rw [weight_E hp hu P Q e ask t (fun x => f x * flag (¬touch V x))]
  congr 1
  funext A
  by_cases h : touch V (history ask t A)
  · simp [h]
  have one : weight p P Q (addresses (history ask t A)) A = 1 := by
    apply prod_eq_one
    intro c hc
    exact if_neg (fun b => h ⟨c,hc,g c b.1 b.2⟩)
  rw [one,one_mul]

theorem hit_eq (hp : 0<p) (hu : p≤1) (P Q V : Mask n)
    (e : ∀ c, P c → Q c) (g : ∀ c, Q c → ¬P c → V c)
    (ask : RuleB n) (t : ℕ) :
    (law p P).E (fun A => flag (touch V (history ask t A))) =
    (law p Q).E (fun A => flag (touch V (history ask t A))) := by
  have a := nohit hp hu P Q V e g ask t (fun _ => 1)
  have m (x) : flag (¬touch V x) = 1-flag (touch V x) := by
    by_cases h : touch V x <;> simp [h]
  simp only [one_mul,m,←Law.sub,Law.const] at a
  linarith

theorem switch (hp : 0<p) (hu : p≤1) (P Q V : Mask n)
    (e : ∀ c, P c → Q c) (g : ∀ c, Q c → ¬P c → V c)
    (ask : RuleB n) (t : ℕ) (f : Hist n → Prop) :
    (law p P).E (fun A => flag (f (history ask t A))) ≤
    (law p Q).E (fun A => flag (f (history ask t A))) +
    (law p Q).E (fun A => flag (touch V (history ask t A))) := by
  rw [← hit_eq hp hu P Q V e g ask t]
  have a := nohit hp hu P Q V e g ask t (fun x => flag (f x))
  apply le_trans (b := (law p P).E (fun A => flag (f (history ask t A)) *
    flag (¬touch V (history ask t A)) + flag (touch V (history ask t A))))
  · apply Law.mono
    intro A
    unfold flag
    split_ifs <;> norm_num
  rw [Law.add,a]
  refine add_le_add ?_ le_rfl
  apply Law.mono
  intro A
  unfold flag
  split_ifs <;> norm_num

#print axioms weight_E
#print axioms weight_le
#print axioms nohit
#print axioms switch
end
end RoundBudget

