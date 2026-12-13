import R5Plant

namespace RoundBudget
open Matched Real Finset Paper01 Paper01.FirstReadNormalForm Paper01.Adaptive
open scoped Classical
noncomputable section
variable {n R : ℕ} {s p q : ℝ}

variable {d : ℝ}
/-- A row with u distinct past observations has density at most p^(-u)
under planting. In one more batch d·p^(-u) probes cost at least d on average. -/
def limit (p d : ℝ) : ℕ → ℕ
  | 0 => 0
  | t+1 => limit p d t + ⌈d * p⁻¹ ^ limit p d t⌉₊

def spill (p d : ℝ) (t : ℕ) (i : Fin n) (x : Hist n) :=
  flag (limit p d t < count i (addresses x))

def added (ask : RuleB n) (t : ℕ) (x : Hist n) :=
  (ask t x).toFinset \ addresses x

theorem split_batch (ask : RuleB n) (t : ℕ) (x : Hist n) (A : Board n) :
    addresses (extendH x (ask t x) A) = addresses x ∪ added ask t x ∧
    Disjoint (addresses x) (added ask t x) := by
  refine ⟨?_,disjoint_sdiff_self_right⟩
  rw [addrExtend]
  ext c
  simp only [added,mem_union,mem_sdiff]
  tauto

theorem next_cost (ask : RuleB n) (t : ℕ) (A : Board n) :
    Reads ask (t+1) A = Reads ask t A + (added ask t (history ask t A)).card := by
  let x := history ask t A
  change (addresses (extendH x (ask t x) A)).card = _
  rw [(split_batch ask t x A).1,card_union_of_disjoint (split_batch ask t x A).2]
  rfl

theorem next_count (ask : RuleB n) (t : ℕ) (A : Board n) (i : Fin n) :
    count i (addresses (history ask (t+1) A)) = count i (addresses (history ask t A)) +
    count i (added ask t (history ask t A)) := by
  let x := history ask t A
  change count i (addresses (extendH x (ask t x) A)) = _
  unfold count
  rw [(split_batch ask t x A).1,filter_union]
  exact card_union_of_disjoint ((split_batch ask t x A).2.mono (filter_subset _ _) (filter_subset _ _))

theorem cross_step (hp : 0 < p) (hu : p ≤ 1) (hd : 0 < d)
    (ask : RuleB n) (t : ℕ) (i : Fin n) :
    (plant p i).E (fun A => spill p d (t+1) i (history ask (t+1) A)) ≤
    (plant p i).E (fun A => spill p d t i (history ask t A)) +
    (weak n p).E (fun A => d⁻¹ * (count i (added ask t (history ask t A)) : ℝ)) := by
  let step := fun x : Hist n => flag (count i (addresses x) ≤ limit p d t ∧
    ⌈d * p⁻¹ ^ limit p d t⌉₊ < count i (added ask t x))
  apply le_trans (b:=(plant p i).E (fun A => spill p d t i (history ask t A) + step (history ask t A)))
  · apply Law.mono
    intro A
    unfold step spill
    rw [next_count,limit]
    by_cases e : limit p d t < count i (addresses (history ask t A))
    · rw [flag_yes e]
      unfold flag
      split_ifs <;> norm_num
    by_cases a : ⌈d * p⁻¹ ^ limit p d t⌉₊ < count i (added ask t (history ask t A))
    · rw [flag_yes (And.intro (le_of_not_gt e) a),flag_no e]
      unfold flag; split <;> norm_num
    rw [flag_no (not_lt.mpr (Nat.add_le_add (le_of_not_gt e) (le_of_not_gt a)))]
    unfold flag; split_ifs <;> norm_num
  rw [Law.add,plant_E hp hu ask t i step]
  refine add_le_add le_rfl (Law.mono _ (fun A => ?_))
  unfold step flag
  split
  next h =>
    rw [mul_one]
    apply le_trans (factor_le hp i _ A)
    apply le_trans (pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hu) h.1)
    rw [←div_eq_inv_mul,le_div_iff₀ hd,mul_comm]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h.2.le)
  rw [mul_zero]
  positivity

theorem cross_total (hp : 0 < p) (hu : p ≤ 1) (hd : 0 < d)
    (ask : RuleB n) (t : ℕ) :
    (∑ i, (plant p i).E (fun A => spill p d t i (history ask t A))) ≤
    (weak n p).E (fun A => d⁻¹ * (Reads ask t A : ℝ)) := by
  induction t with
  | zero => simp [spill,limit,count,Reads,history,run,addresses]
  | succ t ih =>
    have a := sum_le_sum (s:=univ) (fun i _ => cross_step hp hu hd ask t i)
    rw [sum_add_distrib,←Law.sumE _ (fun i A =>
      d⁻¹ * (count i (added ask t (history ask t A)) : ℝ))] at a
    apply a.trans
    apply le_trans (add_le_add ih le_rfl)
    rw [←Law.add]
    apply Law.mono
    intro A
    rw [next_cost,Nat.cast_add,mul_add,←mul_sum,←Nat.cast_sum,count_sum]

#print axioms cross_step
#print axioms cross_total
end
end RoundBudget

