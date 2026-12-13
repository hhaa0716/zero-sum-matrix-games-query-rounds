import Edge2CoarseTree
namespace Edge2.Coarse.Stair
open Finset
noncomputable section
variable {n d : ℕ} {q : Rates} {a : State n} {u v p : ℝ}
def zeroes (a : State n) := a.seen.filter (fun j => a.cache j = false)
def safe (u : ℝ) (y : Vec n) (x : Row n) := flag (pay y x ≤ u)
theorem meanHigh (h : OK q) {y : Vec n} (hy : Dist y)
    (light : ∑ j ∈ zeroes a, y j < v) : q.q*(1-v) ≤ mean (full q.q a) y := by
  have e : ∑ j ∈ (zeroes a)ᶜ, y j = 1-∑ j ∈ zeroes a, y j := by
    linarith [sum_add_sum_compl (zeroes a) y,hy.2]
  have le : ∑ j ∈ (zeroes a)ᶜ, y j * full q.q a j ≤ mean (full q.q a) y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hy.1 _) (reg a h.hq i).1
  have ge : (∑ j ∈ (zeroes a)ᶜ, y j)*q.q ≤ ∑ j ∈ (zeroes a)ᶜ, y j*full q.q a j := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hy.1 _)
    unfold full
    split
    · rename_i he
      have hit : a.cache j = true := by
        by_contra! no
        exact mem_compl.mp hj (mem_filter.mpr ⟨he,by simpa using no⟩)
      simpa only [hit,bit,if_true] using h.hq.2.le
    exact le_rfl
  rw [e] at ge
  exact (show q.q*(1-v) ≤ _ by
    linarith only [mul_le_mul_of_nonneg_left light.le h.hq.1.le]).trans (ge.trans le)

theorem rowBound (h : OK q) (hp : Strict p) {y : Vec n} (hy : Dist y)
    (ht : 0 < u) (ha' : q.q*(1-v) > u) (light : ∑ j ∈ zeroes a, y j < v) (ha : Reach q p a) (hd : a.seen.card ≤ d) :
    E (law q a) (safe u y) ≤ 1-p*decay q^d*(q.q*(1-v)-u) := by
  have hl := bitsDist (reg a h.hp)
  have hr := bitsDist (reg a h.hq)
  have lo := hl.mono (fun x => flag_le (pay y x ≤ u))
  rw [hl.const] at lo
  have lo' : E (bits (full q.p a)) (safe u y) ≤ 1 := lo
  have point (x : Row n) : pay y x + safe u y x ≤ 1+u := by
    have ub : pay y x ≤ 1 := by
      rw [← hy.2]
      apply sum_le_sum
      intro j _
      exact mul_le_of_le_one_right (hy.1 _) (by unfold bit;split <;> norm_num)
    by_cases e : pay y x ≤ u
    · rw [safe,flag_yes e];linarith
    rw [safe,flag_no e];linarith
  have up := hr.mono point
  rw [hr.const,E_add,payMean (reg a h.hq)] at up
  have hh := meanHigh h hy light
  have hi : E (bits (full q.q a)) (safe u y) ≤ 1-(q.q*(1-v)-u) := by linarith
  have hrho : p*decay q^d ≤ a.rho := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (decayOk h).1.le (decayOk h).2.le hd) hp.1.le).trans ha.2
  rw [lawE]
  have hg : 0 < (q.q*(1-v)-u) := sub_pos.mpr ha'
  nlinarith only [mul_le_mul_of_nonneg_left lo' (sub_nonneg.mpr ha.1.2.le),
    mul_le_mul_of_nonneg_left hi ha.1.1.le,mul_le_mul_of_nonneg_right hrho hg.le]


#print axioms rowBound
end
end Edge2.Coarse.Stair