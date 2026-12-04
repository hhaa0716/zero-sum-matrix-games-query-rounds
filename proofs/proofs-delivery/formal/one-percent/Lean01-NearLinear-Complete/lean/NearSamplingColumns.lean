import TerminalCompletion
import NearSamplingRows

/-! In a hidden layer with m surviving column ranks, condition on the entire
external ordering as well as the visible rows. The sample space is the actual
product of full permutations from §8. All counts below are on this fiber. -/
namespace Paper01.NearSamplingColumns

open Finset Lean01.UniformCompletion
open scoped Classical
variable {n : ℕ}

def lower (m : ℕ) : Finset (Fin n) := univ.filter (fun q => q.val < m)
def upper (m : ℕ) : Finset (Fin n) := univ.filter (fun q => m ≤ q.val)

@[simp] theorem mem_lower {m : ℕ} {q : Fin n} : q ∈ lower m ↔ q.val < m := by simp [lower]
@[simp] theorem mem_upper {m : ℕ} {q : Fin n} : q ∈ upper m ↔ m ≤ q.val := by simp [upper]

theorem lower_card (m : ℕ) (hm : m ≤ n) : (lower (n := n) m).card = m := by
  let e : ↥(lower (n:=n) m) ≃ Fin m :=
    { toFun := fun q => ⟨q.val.val,mem_lower.mp q.property⟩
      invFun := fun q => ⟨⟨q.val,q.isLt.trans_le hm⟩,mem_lower.mpr (by exact q.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

theorem remaining_card (S : Finset (Fin n)) : Fintype.card (Remaining S) = n - S.card := by
  classical
  simp [Remaining,Fintype.card_subtype_compl]

theorem remaining_upper (m : ℕ) (hm : m ≤ n) : Fintype.card (Remaining (upper (n:=n) m)) = m := by
  let e : Remaining (upper (n:=n) m) ≃ Fin m :=
    { toFun := fun q => ⟨q.val.val, lt_of_not_ge (fun h => q.property (mem_upper.mpr h))⟩
      invFun := fun q => ⟨⟨q.val, q.isLt.trans_le hm⟩, fun h => (mem_upper.mp h).not_gt q.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

/-- The conditional chance of a disagreement at a fixed cell is at most
(|R|/(n-|S|)) (s/m). This statement does not assume independence between
distinct queries or distinct positions in a permutation. -/
theorem joint_count (S R : Finset (Fin n)) (m s : ℕ) (hm : m ≤ n) (hs : s ≤ m)
    (hR : ∀ a ∈ R, a ∉ S) (br bc : Equiv.Perm (Fin n)) (q : Fin n × Fin n) :
    ((wholeFiber S (upper m) br bc).filter (fun w => w.1.symm q.1 ∈ R ∧ (w.2.symm q.2).val < s)).card *
      ((n-S.card)*m) ≤ (R.card*s)*(wholeFiber S (upper m) br bc).card := by
  classical
  let W := wholeFiber S (upper m) br bc
  let F (w : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := (w.1.symm q.1, w.2.symm q.2)
  have subset : W.filter (fun w => w.1.symm q.1 ∈ R ∧ (w.2.symm q.2).val < s) =
      W.filter (fun w => F w ∈ R ×ˢ lower s) := by ext w; simp [F]
  have one (a : Fin n × Fin n) (ha : a ∈ R ×ˢ lower s) :
      (W.filter (fun w => F w = a)).card * ((n-S.card)*m) ≤ W.card := by
    obtain ⟨hr, hcol⟩ := mem_product.mp ha
    have indexC : a.2 ∉ upper m := by
      rw [mem_upper]
      exact (lt_of_lt_of_le (mem_lower.mp hcol) hs).not_ge
    have same : W.filter (fun w => F w = a) = W.filter (fun w => (w.1 a.1,w.2 a.2) = q) := by
      ext w
      simp only [mem_filter,F,Prod.ext_iff,Equiv.symm_apply_eq]
      tauto
    rw [same]
    have h := full_cell_count S (upper m) br bc ⟨a.1,hR _ hr⟩ ⟨a.2,indexC⟩ q
    simpa only [Fintype.card_prod,remaining_card S,remaining_upper m hm] using h
  change (W.filter _).card * _ ≤ _ * W.card
  rw [subset, ← sum_card_fiberwise_eq_card_filter, sum_mul]
  calc
    _ ≤ ∑ _a ∈ R ×ˢ lower (n:=n) s, W.card := sum_le_sum one
    _ = _ := by simp [lower_card s (hs.trans hm),Nat.mul_assoc]

private theorem swap_filter (S T : Finset (Fin n)) (br bc : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Prop) :
    ((wholeFiber S T br bc).filter P).card =
    ((wholeFiber T S bc br).filter (fun w => P w.swap)).card := by
  classical
  apply card_equiv (Equiv.prodComm _ _)
  rintro ⟨r,c⟩
  simp [wholeFiber, and_comm]

private theorem swap_full (S T : Finset (Fin n)) (br bc : Equiv.Perm (Fin n)) :
    (wholeFiber S T br bc).card = (wholeFiber T S bc br).card := by
  simpa using swap_filter S T br bc (fun _ => True)

/-- A fixed output on a prefix fiber can put mass c or more on the
as-yet-hidden terminal column on a fraction at most 1/(c m) of completions. -/
theorem terminal_heavy (S : Finset (Fin n)) (m : ℕ) (hm : m ≤ n)
    (br bc : Equiv.Perm (Fin n)) (p : Fin n) (hp : p.val < m)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (ht : ∑ j, y j = 1) (c : ℝ) (hc : 0 < c) :
    (((wholeFiber S (upper m) br bc).filter (fun w => c ≤ y (w.2 p))).card : ℝ) *
      (c*(m:ℝ)) ≤ (wholeFiber S (upper m) br bc).card := by
  classical
  let x : HiddenPath.Search.Mixed (Fin n) := ⟨y,hy,ht⟩
  let ix : Remaining (upper (n:=n) m) := ⟨p,by simpa using hp⟩
  have h := HiddenPath.Search.heavy_terminal_fiber_count (upper m) S bc br ix x hc
  rw [swap_filter S (upper m) br bc, swap_full S (upper m) br bc]
  simpa [x,ix,remaining_upper m hm] using h

#print axioms joint_count
#print axioms terminal_heavy

private theorem whole_product (S T : Finset (Fin n)) (br bc : Equiv.Perm (Fin n)) :
    wholeFiber S T br bc = NearSamplingRows.fiber S br ×ˢ NearSamplingRows.fiber T bc := by
  ext w
  simp [wholeFiber,NearSamplingRows.fiber]

/-- Exact conditional probability 1/m on each of the m physically available
column labels, for any fixed position inside the surviving layer. -/
theorem terminal_uniform (S : Finset (Fin n)) (m : ℕ) (hm : m ≤ n)
    (br bc : Equiv.Perm (Fin n)) (p u : Fin n) (hp : p.val<m) (hu : u.val<m) :
    ((wholeFiber S (upper m) br bc).filter (fun w => w.2 p = bc u)).card * m =
      (wholeFiber S (upper m) br bc).card := by
  classical
  have cardRem : n - (upper (n:=n) m).card = m :=
    (remaining_card _).symm.trans (remaining_upper m hm)
  have one := NearSamplingRows.row_exact (upper m) bc p u
    (fun h => hp.not_ge (mem_upper.mp h)) (fun h => hu.not_ge (mem_upper.mp h))
  rw [Fintype.card_fin,cardRem] at one
  rw [whole_product,filter_product_right (fun w : Equiv.Perm (Fin n) => w p = bc u),
    card_product,card_product,Nat.mul_assoc,one]

/-- The next nested set contains a given currently available physical label
on exactly s/m of completions, after the stronger outer-order conditioning. -/
theorem next_uniform (S : Finset (Fin n)) (m s : ℕ) (hm : m ≤ n) (hs : s ≤ m)
    (br bc : Equiv.Perm (Fin n)) (u : Fin n) (hu : u.val < m) :
    ((wholeFiber S (upper m) br bc).filter (fun w => (w.2.symm (bc u)).val<s)).card * m =
      s*(wholeFiber S (upper m) br bc).card := by
  classical
  let W := wholeFiber S (upper m) br bc
  have membership : W.filter (fun w => (w.2.symm (bc u)).val < s) =
      W.filter (fun w => w.2.symm (bc u) ∈ lower s) := by ext w; simp
  change (W.filter _).card * m = s*W.card
  rw [membership, ← sum_card_fiberwise_eq_card_filter, sum_mul]
  calc
    _ = ∑ _p ∈ lower (n:=n) s, W.card := by
      apply sum_congr rfl
      intro p hp
      have events : W.filter (fun w => w.2.symm (bc u) = p) =
          W.filter (fun w => w.2 p = bc u) := by
        ext w
        simp only [mem_filter,Equiv.symm_apply_eq]
        tauto
      rw [events]
      exact terminal_uniform S m hm br bc p u ((mem_lower.mp hp).trans_le hs) hu
    _ = _ := by simp [lower_card s (hs.trans hm)]

#print axioms terminal_uniform
#print axioms next_uniform

end Paper01.NearSamplingColumns
