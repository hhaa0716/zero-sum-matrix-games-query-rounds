import GapScalarTail
import GapScalarMoment

namespace Paper01.GapScalarTail
open Finset GapScalarMoment
open scoped Classical
noncomputable section

def rowSet {N m : ℕ} (i : Fin N) : Finset (Fin N × Fin m) :=
  univ.filter (fun a => a.1=i)

private theorem fair_eq {N m : ℕ} (z : (Fin N × Fin m) → Bool) :
    fair z = board (fun _ => 1/2) z := by
  unfold fair board
  have h (a : Fin N × Fin m) : bern (1/2) (z a) = 1/2 := by
    cases (z a) <;> norm_num [bern]
  simp_rw [h]
  simp

private theorem planted_eq {N m : ℕ} (i : Fin N) (d : ℝ) (z : (Fin N × Fin m) → Bool) :
    planted (rowSet i) d z = board (fun r => if r=i then 1/2+d else 1/2) z := by
  unfold planted fair like board
  rw [← show (∏ _a : Fin N × Fin m, (1/2:ℝ)) = (1/2:ℝ)^Fintype.card (Fin N × Fin m) by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases hr : a.1=i <;> cases z a <;> simp [rowSet,bern,bias,hr] <;> ring

private theorem good_mass {X : Type*} [Fintype X] (P : X → ℝ) (G E : X → Prop)
    [DecidablePred G] [DecidablePred E]
    (pn : ∀ x, 0 ≤ P x) (pt : ∑ x,P x = 1)
    (inc : ∀ x, ¬ G x → E x)
    (bad : ∑ x ∈ univ.filter E, P x ≤ 1/24) :
    23/24 ≤ ∑ x ∈ univ.filter G, P x := by
  classical
  let S := univ.filter G
  have sub : Sᶜ ⊆ univ.filter E := by
    intro x hx
    simp only [S,mem_compl,mem_filter,mem_univ,true_and] at hx ⊢
    exact inc x hx
  have h := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pn x)
  have eq := sum_add_sum_compl S P
  rw [pt] at eq
  change 23/24 ≤ ∑ x ∈ S,P x
  linarith

theorem fair_good {N m : ℕ} [NeZero N] (hm : 0<m) {d : ℝ} (hd : 0<d)
    (size : 8*Real.log (48*(N:ℝ)) ≤ (m:ℝ)*d^2) :
    23/24 ≤ ∑ z ∈ univ.filter (fun z : Fin N × Fin m → Bool =>
       ∀ i, mean z i ≤ 1/2+d/4), fair z := by
  have bound := concentration hm (fun _ : Fin N => (1/2:ℝ)) (fun _ => by constructor <;> norm_num) hd size
  simp only [← fair_eq] at bound
  refine good_mass (X:=(Fin N × Fin m) → Bool) fair
    (fun z => ∀ i, mean z i ≤ 1/2+d/4)
    (fun z => ∃ i, d/4 ≤ |mean z i-1/2|)
    fair_nonneg fair_sum ?_ ?_
  · intro z hz
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,le_trans (by linarith : d/4 ≤ mean z i-1/2) (le_abs_self _)⟩
  · apply le_trans _ bound
    apply le_of_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp

set_option maxHeartbeats 1000000 in
theorem planted_good {N m : ℕ} [NeZero N] (i : Fin N) (hm : 0<m) {d : ℝ} (hd : 0<d)
    (ht : d ≤ 1/2) (size : 8*Real.log (48*(N:ℝ)) ≤ (m:ℝ)*d^2) :
    23/24 ≤ ∑ z ∈ univ.filter (fun z : Fin N × Fin m → Bool =>
       1/2+3*d/4 ≤ mean z i), planted (rowSet i) d z := by
  let p (r : Fin N) : ℝ := if r=i then 1/2+d else 1/2
  have bounds (r : Fin N) : p r ∈ Set.Icc (0:ℝ) 1 := by
    unfold p; split <;> constructor <;> linarith
  have bound := concentration hm p bounds hd size
  change (∑ z ∈ univ.filter (fun z : Fin N × Fin m → Bool => ∃ r, d/4 ≤ |mean z r - p r|),
    board (fun r => if r=i then 1/2+d else 1/2) z) ≤ 1/24 at bound
  simp only [← planted_eq] at bound
  refine good_mass (X:=(Fin N × Fin m) → Bool) (planted (rowSet i) d)
    (fun z => 1/2+3*d/4 ≤ mean z i)
    (fun z => ∃ r, d/4 ≤ |mean z r-p r|)
    (planted_nonneg _ hd.le ht) (planted_sum _ d) ?_ ?_
  · intro z hz
    simp only [not_le] at hz
    refine ⟨i, ?_⟩
    simp only [p,if_pos rfl]
    apply le_trans _ (neg_le_abs _)
    linarith
  · apply le_trans _ bound
    apply le_of_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp

end
end Paper01.GapScalarTail
#print axioms Paper01.GapScalarTail.fair_good
#print axioms Paper01.GapScalarTail.planted_good
