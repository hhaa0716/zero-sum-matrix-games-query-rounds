import GapRadMax
import FiniteImageLaw

/-! Likelihoods and push-forward to a fixed, possibly sparse, set of observed bits. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Paper01.GapScalarMoment
variable {α : Type*} [Fintype α] [DecidableEq α]

def fair (_z : α → Bool) : ℝ := (1/2:ℝ) ^ Fintype.card α
def bias (d : ℝ) (b : Bool) : ℝ := if b then 1 + 2*d else 1-2*d
def like (S : Finset α) (d : ℝ) (z : α → Bool) : ℝ :=
  ∏ a, if a ∈ S then bias d (z a) else 1
def planted (S : Finset α) (d : ℝ) (z : α → Bool) : ℝ :=
  fair z * like S d z

omit [DecidableEq α] in
theorem fair_nonneg (z : α → Bool) : 0 ≤ fair z := by unfold fair; positivity
theorem fair_sum : ∑ z : α → Bool, fair z = 1 := by simp [fair]

theorem like_nonneg (S : Finset α) {d : ℝ} (hd : 0 ≤ d) (ht : d ≤ 1/2)
    (z : α → Bool) : 0 ≤ like S d z := by
  apply prod_nonneg
  intro i _
  split_ifs
  · unfold bias
    split <;> linarith
  · norm_num

theorem planted_nonneg (S : Finset α) {d : ℝ} (hd : 0 ≤ d) (ht : d ≤ 1/2)
    (z : α → Bool) : 0 ≤ planted S d z := mul_nonneg (fair_nonneg _) (like_nonneg _ hd ht _)

private theorem factor (f : α → Bool → ℝ) :
    (∑ z : α → Bool, fair z * ∏ i, f i (z i)) = ∏ i, ∑ b : Bool, (1/2:ℝ) * f i b := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  simp [prod_mul_distrib,fair]

theorem like_mean (S : Finset α) (d : ℝ) : ∑ z, fair z * like S d z = 1 := by
  unfold like
  rw [factor (fun i b => if i ∈ S then bias d b else 1)]
  apply prod_eq_one
  intro i _
  by_cases h : i ∈ S <;> simp [h,bias]
  ring

theorem planted_sum (S : Finset α) (d : ℝ) : ∑ z, planted S d z = 1 := like_mean S d

theorem like_pair (S T : Finset α) (hST : Disjoint S T) (d : ℝ) :
    ∑ z, fair z * (like S d z * like T d z) = 1 := by
  unfold like
  simp_rw [← prod_mul_distrib]
  rw [factor (fun i b => (if i ∈ S then bias d b else 1) * (if i ∈ T then bias d b else 1))]
  apply prod_eq_one
  intro i _
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun h => disjoint_left.mp hST hs h
    simp [hs,ht,bias]
    ring
  · by_cases ht : i ∈ T <;> simp [hs,ht,bias]
    ring

theorem like_second (S : Finset α) (d : ℝ) :
    ∑ z, fair z * (like S d z)^2 = (1+4*d^2)^S.card := by
  unfold like
  simp_rw [← prod_pow]
  rw [factor (fun i b => (if i ∈ S then bias d b else 1)^2)]
  calc
    _ = ∏ i : α, (if i ∈ S then 1+4*d^2 else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [h,bias]
      ring
    _ = _ := by simp

private def atom (H : Finset α) (d : ℝ) (i : α) (b : Bool) : ℝ :=
  (1/2:ℝ) * (if i ∈ H then bias d b else 1)

omit [Fintype α] in
private theorem atom_sum (H : Finset α) (d : ℝ) (i : α) :
    ∑ b : Bool, atom H d i b = 1 := by
  by_cases h : i ∈ H <;> simp [h,bias,atom]
  ring

private theorem planted_factor (H : Finset α) (d : ℝ) (z : α → Bool) :
    planted H d z = ∏ i, atom H d i (z i) := by
  simp only [planted,like,fair,atom,prod_mul_distrib,prod_const,card_univ]

theorem fiber (M H : Finset α) (d : ℝ) (v : M → Bool) :
    Upper.FiniteImageLaw.mass (planted H d) (fun z : α → Bool => fun i : M => z i) v =
      ∏ i : M, (1/2:ℝ)*(if i.val ∈ H then bias d (v i) else 1) := by
  let ok (i : α) (b : Bool) := ∀ hi : i ∈ M, b = v ⟨i,hi⟩
  let f (i : α) (b : Bool) := if ok i b then atom H d i b else 0
  have eq (z : α → Bool) : (if (fun i : M => z i) = v then planted H d z else 0) =
      ∏ i, f i (z i) := by
    by_cases h : (fun i : M => z i) = v
    · rw [if_pos h,planted_factor]
      exact prod_congr rfl fun i _ => (if_pos (fun hi => congrFun h ⟨i,hi⟩)).symm
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      symm
      apply prod_eq_zero (mem_univ (i : α))
      exact if_neg (fun g => hi (g i.property))
  unfold Upper.FiniteImageLaw.mass
  calc
    _ = ∑ z : α → Bool, ∏ i, f i (z i) := by
      apply sum_congr rfl
      intro z _
      by_cases h : (fun i : M => z i) = v <;> simpa [h] using eq z
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = ∏ i ∈ M, ∑ b : Bool, f i b := by
      apply (prod_subset (subset_univ M) ?_).symm
      intro i _ hi
      have unit (b : Bool) : ok i b := fun h => (hi h).elim
      simpa [f,unit] using atom_sum H d i
    _ = _ := by
      rw [← Finset.prod_attach]
      apply prod_congr rfl
      intro i _
      have cond (b : Bool) : ok i b ↔ b = v i := ⟨fun h => h i.property,fun h _ => h⟩
      simp [f,cond,atom]

theorem projection (M H : Finset α) (d : ℝ) (F : (α → Bool) → ℝ)
    (adapt : ∀ z w, (∀ i ∈ M, z i = w i) → F z = F w) :
    ∑ z, planted H d z * F z = ∑ z, fair z * like (M ∩ H) d z * F z := by
  let r := fun z : α → Bool => fun i : M => z i
  let pred := fun v : M → Bool => F (fun i => if hi : i ∈ M then v ⟨i,hi⟩ else false)
  have ev (z : α → Bool) : F z = pred (r z) := by
    apply adapt
    intro i hi
    simp [hi,r]
  change _ = ∑ z, planted (M ∩ H) d z * F z
  simp_rw [ev]
  rw [← Upper.FiniteImageLaw.transport (planted H d) r pred,
      ← Upper.FiniteImageLaw.transport (planted (M ∩ H) d) r pred]
  apply sum_congr rfl
  intro v _
  congr 1
  rw [show r = (fun z : α → Bool => fun i : M => z i) from rfl,fiber,fiber]
  apply prod_congr rfl
  intro i _
  simp [i.property]

#print axioms like_mean
#print axioms like_pair
#print axioms like_second
#print axioms fiber
#print axioms projection
end Paper01.GapScalarMoment
