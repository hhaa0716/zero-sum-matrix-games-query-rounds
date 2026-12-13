import Edge2CoarseKernel
namespace Edge2.Coarse
open Finset
noncomputable section
variable {n m d : ℕ} {q : Rates} {a : State n} {j : Fin n} {p : ℝ}
def decay (q : Rates) := q.q*(1-q.q)
def gap (q : Rates) := q.q/2-threshold q
def delta (q : Rates) (p : ℝ) (d : ℕ) := p*decay q^d*gap q
def Reach (q : Rates) (p : ℝ) (a : State n) :=
  Good a ∧ p*decay q^a.seen.card ≤ a.rho
def count (d : ℕ) (a : State n) := (a.seen.card:ℝ)/d
def safe (q : Rates) (y : Vec n) (x : Row n) := flag (pay y x ≤ threshold q)
theorem decayOk (h : OK q) : Strict (decay q) := by
  obtain ⟨a,b⟩ := h.hq
  unfold decay
  exact ⟨mul_pos a (sub_pos.mpr b),by nlinarith⟩
theorem deltaPos (h : OK q) (hp : Strict p) (d : ℕ) : 0 < delta q p d :=
  mul_pos (mul_pos hp.1 (pow_pos (decayOk h).1 d)) (sub_pos.mpr h.small)
theorem extend (h : OK q) (_hp : Strict p) (ha : Reach q p a) (hj : j ∉ a.seen)
    (b : Bool) : Reach q p (push q a j b) := by
  refine ⟨pushGood h ha.1 j b,?_⟩
  have hs : (push q a j b).seen.card = a.seen.card + 1 := card_insert_of_notMem hj
  rw [hs,pow_succ,← mul_assoc]
  have he : decay q ≤ atom q.q b := by
    obtain ⟨l,r⟩ := h.hq
    unfold decay
    cases b <;> simp only [atom,if_true,Bool.false_eq_true,if_false] <;> nlinarith
  have bound : pred q a b ≤ 1 := by
    have e := predone q a
    have ht := predpos h ha.1 true
    have hf := predpos h ha.1 false
    cases b <;> linarith
  change _ ≤ a.rho * atom q.q b / pred q a b
  exact (mul_le_mul ha.2 he (decayOk h).1.le ha.1.1.le).trans
    (le_div_iff₀ (predpos h ha.1 b) |>.mpr
      (mul_le_of_le_one_right (mul_nonneg ha.1.1.le (atompos h.hq b).le) bound))

theorem payMean {r : Vec n} (hv : ∀ j, Valid (r j)) (y : Vec n) :
    E (bits r) (pay y) = mean r y := by
  have h := bitsDist hv
  have one (i : Fin n) : E (bits r) (fun x => bit (x i)) = r i := by
    have e := independent r i bit (g:=fun _ => 1) (fun _ => rfl)
    simp only [mul_one,h.const] at e
    exact e.trans (by simp [E,atom,bit])
  unfold pay
  rw [E_sum _ univ (fun (i : Fin n) (x : Row n) => y i * bit (x i))]
  exact sum_congr rfl (fun i _ => by rw [E_scale,one])

theorem meanHigh (h : OK q) {y : Vec n} (hy : Dist y) (spread : Spread d y)
    (hd : a.seen.card ≤ d) : q.q/2 ≤ mean (full q.q a) y := by
  have low := spread.2 _ hd
  have pos := h.hq.1
  have e : ∑ j ∈ a.seenᶜ, y j = 1-∑ j ∈ a.seen, y j := by
    linarith [sum_add_sum_compl a.seen y,hy.2]
  have le : ∑ j ∈ a.seenᶜ, y j * full q.q a j ≤ mean (full q.q a) y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hy.1 _) (reg a h.hq i).1
  have eq : ∑ j ∈ a.seenᶜ, y j * full q.q a j = (1-∑ j ∈ a.seen, y j)*q.q := by
    rw [← e,sum_mul]
    apply sum_congr rfl
    intro j hj; rw [full,if_neg (mem_compl.mp hj)]
  rw [eq] at le
  nlinarith

theorem rowBound (h : OK q) (hp : Strict p) {y : Vec n} (hy : Dist y)
    (spread : Spread d y) (ha : Reach q p a) (hd : a.seen.card ≤ d) :
    E (law q a) (safe q y) ≤ 1-delta q p d := by
  have hl := bitsDist (reg a h.hp)
  have hr := bitsDist (reg a h.hq)
  have lo := hl.mono (fun x => flag_le (pay y x ≤ threshold q))
  rw [hl.const] at lo
  have lo' : E (bits (full q.p a)) (safe q y) ≤ 1 := lo
  have point (x : Row n) : pay y x + safe q y x ≤ 1+threshold q := by
    have ub : pay y x ≤ 1 := by
      rw [← hy.2]
      apply sum_le_sum
      intro j _
      exact mul_le_of_le_one_right (hy.1 _) (by unfold bit;split <;> norm_num)
    have ht : 0 < threshold q := add_pos (add_pos h.hp.1 h.he) h.hs
    by_cases e : pay y x ≤ threshold q
    · rw [safe,flag_yes e];linarith
    rw [safe,flag_no e];linarith
  have up := hr.mono point
  rw [hr.const,E_add,payMean (reg a h.hq)] at up
  have hh := meanHigh h hy spread hd
  have hi : E (bits (full q.q a)) (safe q y) ≤ 1-gap q := by unfold gap;linarith
  have hrho : p*decay q^d ≤ a.rho := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (decayOk h).1.le (decayOk h).2.le hd) hp.1.le).trans ha.2
  rw [lawE,delta]
  have hg : 0 < gap q := sub_pos.mpr h.small
  nlinarith only [mul_le_mul_of_nonneg_left lo' (sub_nonneg.mpr ha.1.2.le),
    mul_le_mul_of_nonneg_left hi ha.1.1.le,mul_le_mul_of_nonneg_right hrho hg.le]

#print axioms rowBound
end
end Edge2.Coarse
