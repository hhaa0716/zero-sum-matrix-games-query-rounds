import Edge2AdviceGeometry
import Edge2AdviceLayout
import Edge2AdvicePromise
import Edge2Spread

namespace Edge2.Advice
open Finset MeasureTheory
noncomputable section
variable {n N H K d m r l : ℕ} {s p u ε t x Q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def FineOK (M : Mask r N) (t s : ℝ) (d : ℕ) (B : Board m N) :=
  Feasible M t B ∧ diffuse s d B
def FineTest (s : ℝ) (d : ℕ) (y : Vec N) (B : Board m N) :=
  Spread d y ∧ ∀ i, Fit s y (B i)
theorem hardFine (hm : 0 < m) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1/48)
    (hu : 0 ≤ u) (hp : Strict p)
    (he : 0 < ε) (small : ε ≤ (1/24)^2 / (1+576*s^2)^d) (hl : 144 ≤ l)
    (hscale : 8 ≤ (l:ℝ)*s^2*ε)
    (num : allowance s p u m d + (1/20 + spreadError N m l ε) ≤ 5/12)
    {M : Mask r N}
    (stat : E (priorLaw m N s p) (fun B => flag (¬Feasible M t B)) ≤ 1/20) :
    Hard m N d (priorLaw m N s p) (FineOK M t s d) (FineTest s d) (allowance s p u m d) := by
  have hP : Dist (priorLaw m N s p) := densityDist hs (by linarith) (fun _ => hp)
  have hn : 0 ≤ allowance s p u m d := by
    have e := hp.1
    unfold allowance initial drift
    positivity
  refine ⟨hm,hd,hP,hn,?_,?_⟩
  · have le (B : Board m N) :
        flag (¬FineOK M t s d B) ≤ flag (¬Feasible M t B) + flag (¬diffuse s d B) := by
      by_cases h : Feasible M t B
      · rw [flag_no (not_not.mpr h),zero_add]
        simp only [FineOK,h,true_and,le_refl]
      rw [flag_yes h]
      exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
    have e := hP.mono le
    rw [E_add] at e
    exact (add_le_add le_rfl (e.trans (add_le_add stat
      (diffusion hm hs hs' hp he small hl hscale N)))).trans num
  intro T
  exact (expectedCost T hd hs (by linarith) hu hp).trans_eq (by unfold allowance;ring)

theorem pairs (hK : 0 < K) (h : K ≤ n) (e : K=2*H) (hn : 4*K*N ≤ n)
    (hN : 0 < N) (hm : 2*m ≤ N) (hr : r ≤ N) :
    ∃ b : Blocks (standard hK h) (Fin H) (Rows m r) (Cols N), ∀ g, multiplicity b g = 2 := by
  let E := Fintype.equivOfCardEq (show Fintype.card (Fin K) = Fintype.card (Fin H × Bool) by
    simp [e,mul_comm])
  have row : K + Fintype.card (Fin H) * Fintype.card (Rows m r) ≤ n := by
    simp only [Rows,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    rw [e] at hn ⊢
    nlinarith [Nat.mul_le_mul_left H hm,Nat.mul_le_mul_left H hr]
  have col : Fintype.card (Cols N) ≤ n/K := by
    rw [Nat.le_div_iff_mul_le hK]
    simp only [Cols,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith
  obtain ⟨b,hb⟩ := arrange hK h (fun c => (E c).1) row col
  refine ⟨b,fun g => ?_⟩
  unfold multiplicity
  rw [hb]
  have eq := Equiv.sum_comp E (fun a : Fin H × Bool => flag (a.1=g))
  rw [eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib,uniqueFlag]
  norm_num

theorem fineEnd (hK : 0 < K) (h : K ≤ n) (e : K=2*H) (hn : 4*K*N ≤ n)
    (hN : 0 < N) (hm : 0<m) (hsz : 2*m ≤ N) (hr : 0 < r) (hr' : r ≤ N)
    (hs : 0 < s) (hs' : s ≤ 1/48) (hx : 8*(H:ℝ)*x ≤ s)
    (ht : 0 ≤ t) {M : Mask r N} (lim : Limited M s)
    (hard : Hard m N d (priorLaw m N s p) (FineOK M t s d) (FineTest s d) (allowance s p u m d))
    (alg : Solver (standard hK h) μ x Q) : (m:ℝ)*d/128 ≤ Q := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨b,hb⟩ := pairs hK h e hn hN hsz hr'
  apply transfer b (gadget M) hK hard nz _ _ alg
  · intro B g
    obtain ⟨z,hz,fit⟩ := lift ht g.1
    exact ⟨z,hz,fun i c => by rw [hb];linarith [fit i]⟩
  intro B g z hz fit
  have h2 : (H:ℝ)*(1/(K:ℝ)) = 1/2 := by
    have k : (K:ℝ) = 2*H := by exact_mod_cast e
    field_simp
    linarith
  have le : (Fintype.card (Fin H):ℝ)*(1/(K:ℝ)+x) ≤ 1/2+s/8 := by
    rw [Fintype.card_fin,mul_add,h2]
    linarith
  obtain ⟨dy,hf⟩ := back hs hs' hr lim hz (fun i => (fit i).trans le)
  exact ⟨g.2 _ dy hf,hf⟩
#print axioms hardFine
#print axioms pairs
#print axioms fineEnd
end
end Edge2.Advice