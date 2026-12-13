import Edge2Kernel

/-! The reciprocal posterior is discounted by the unused row budget. This
direct supermartingale avoids introducing an auxiliary stream or a stopping
inequality. The count term pays one unit of 1/d per fresh read. -/
namespace Edge2
open Finset
noncomputable section
variable {n m d : ℕ} {a : State n} {s q u : ℝ} {j : Fin n}
def bias (s : ℝ) := 1/2+8*s
def drift (s : ℝ) := 1+342*s^2

theorem strictBias (hs : 0 < s) (hs' : s ≤ 1/32) : Strict (bias s) := by
  unfold bias; constructor <;> linarith
theorem regBias (hs : 0 < s) (hs' : s ≤ 1/32) : Regular (bias s) :=
  Or.inr (Or.inr (by unfold bias;constructor <;> linarith))

theorem inverseIdentity (hq : Strict q) (ha : Good a) :
    pred q a true / posterior q a true + pred q a false / posterior q a false =
      (1 + (1-a.rho)^2 * (q-1/2)^2 / (q*(1-q))) / a.rho := by
  have hq0 := hq.1
  have hq1 := sub_pos.mpr hq.2
  have h0 := ha.1
  simp only [posterior,div_div_eq_mul_div]
  simp [pred,atom]
  field_simp
  ring

theorem inverseStep (hs : 0 < s) (hs' : s ≤ 1/32) (ha : Good a) :
    pred (bias s) a true / posterior (bias s) a true +
    pred (bias s) a false / posterior (bias s) a false ≤ drift s / a.rho := by
  have hq := strictBias hs hs'
  rw [inverseIdentity hq ha]
  apply div_le_div_of_nonneg_right _ ha.1.le
  have hb : 3/16 ≤ bias s * (1-bias s) := by unfold bias; nlinarith
  unfold drift
  apply add_le_add_right
  rw [div_le_iff₀ (by linarith)]
  have ht : (1-a.rho)^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  calc
    _ ≤ 1 * (bias s - 1/2)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = 64*s^2 := by unfold bias; ring
    _ ≤ 342*s^2*(3/16) := by nlinarith [sq_nonneg s]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

def low (s u : ℝ) (d : ℕ) (a : State n) :=
  if a.seen.card ≤ d then u * drift s ^ (d-a.seen.card) / a.rho else 0
def penalty (s u : ℝ) (d : ℕ) (a : State n) :=
  low s u d a + 2*a.rho + (a.seen.card:ℝ)/d

theorem lowNN (s : ℝ) (hu : 0 ≤ u) (ha : Good a) (d : ℕ) :
    0 ≤ low s u d a := by
  have hp := ha.1
  unfold low drift
  split <;> positivity

theorem penNN (s : ℝ) (hu : 0 ≤ u) (ha : Good a) (d : ℕ) :
    0 ≤ penalty s u d a := by
  have hp := ha.1
  have hl := lowNN s hu ha d
  unfold penalty
  positivity

theorem lowStep (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u)
    (ha : Good a) (fresh : j ∉ a.seen) (d : ℕ) :
    pred (bias s) a true * low s u d (push (bias s) a j true) +
    pred (bias s) a false * low s u d (push (bias s) a j false) ≤ low s u d a := by
  by_cases hd : a.seen.card+1 ≤ d
  · let C := u*drift s^(d-(a.seen.card+1))
    have hn : 0 ≤ C := by unfold C drift; positivity
    have hi := mul_le_mul_of_nonneg_left (inverseStep hs hs' ha) hn
    simp only [low,push,card_insert_of_notMem fresh,if_pos hd,
      if_pos (show a.seen.card ≤ d by omega)]
    rw [show d-a.seen.card = d-(a.seen.card+1)+1 by omega,pow_succ]
    unfold C at hi
    convert hi using 1 <;> first | rfl | ring
  · have he (b : Bool) : low s u d (push (bias s) a j b) = 0 := by
      simp [low,push,card_insert_of_notMem fresh,hd]
    rw [he,he,mul_zero,mul_zero,zero_add]
    exact lowNN s hu ha d

theorem penStep (hs : 0 < s) (hs' : s ≤ 1/32) (hu : 0 ≤ u)
    (ha : Good a) (fresh : j ∉ a.seen) (d : ℕ) :
    pred (bias s) a true * penalty s u d (push (bias s) a j true) +
    pred (bias s) a false * penalty s u d (push (bias s) a j false) ≤
    penalty s u d a + 1/(d:ℝ) := by
  have hq := strictBias hs hs'
  have lo := lowStep hs hs' hu ha fresh d
  have av : pred (bias s) a true * (push (bias s) a j true).rho +
      pred (bias s) a false * (push (bias s) a j false).rho = a.rho := by
    change pred (bias s) a true * posterior (bias s) a true +
      pred (bias s) a false * posterior (bias s) a false = a.rho
    rw [bayes hq ha,bayes hq ha];simp [atom];ring
  have ct (b : Bool) : ((push (bias s) a j b).seen.card:ℝ) = a.seen.card+1 := by
    simp [push,card_insert_of_notMem fresh]
  unfold penalty
  rw [ct,ct]
  linear_combination lo + 2*av + ((a.seen.card+1:ℝ)/(d:ℝ))*(predone (bias s) a)

def risk (s u : ℝ) (d : ℕ) (h : History m n) := ∑ i, penalty s u d (h i)
theorem riskStep {h : History m n} {i : Fin m} (hs : 0 < s) (hs' : s ≤ 1/32)
    (hu : 0 ≤ u) (ha : Good (h i)) (fresh : j ∉ (h i).seen) (d : ℕ) :
    pred (bias s) (h i) true * risk s u d (advance (bias s) h i j true) +
    pred (bias s) (h i) false * risk s u d (advance (bias s) h i j false) ≤
    risk s u d h + 1/(d:ℝ) := by
  let A := ∑ k ∈ univ.erase i, penalty s u d (h k)
  have eq (b : Bool) : risk s u d (advance (bias s) h i j b) =
      A + penalty s u d (push (bias s) (h i) j b) := by
    unfold risk
    rw [← sum_erase_add _ _ (mem_univ i)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro k hk;rw [advance,Function.update_of_ne (mem_erase.mp hk).1]
    · rw [advance,Function.update_self]
  have eq0 : risk s u d h = A + penalty s u d (h i) :=
    (sum_erase_add _ (fun k => penalty s u d (h k)) (mem_univ i)).symm
  rw [eq,eq,eq0]
  linear_combination penStep hs hs' hu ha fresh d + A*(predone (bias s) (h i))

#print axioms inverseStep
#print axioms riskStep
end
end Edge2
