import U3Base
namespace Thin
noncomputable section
variable {p η H g : ℝ} {x : State} {a z : Bool} {t : ℕ}

theorem on_initial (h : Valid p η H true t x) : x.on=true := by
  induction h with
  | init => rfl
  | step _ _ _ ih => exact on_mono ih

theorem b_nonneg (h : Valid p η H a t x) : 0≤x.b := by
  cases h with
  | init => exact le_rfl
  | step _ _ _ => exact le_max_left .. 
theorem r_nonneg (h : Valid p η H a t x) : 0≤x.r := by
  cases h with
  | init => exact le_rfl
  | step _ _ _ => exact le_max_left ..
theorem e_nonneg (h : Valid p η H a t x) : 0≤x.e := by
  induction h with
  | init => exact le_rfl
  | step _ _ _ ih => dsimp [step];split;exact ih;exact le_max_left ..
theorem d_nonneg (h : Valid p η H a t x) : 0≤x.d := by
  induction h with
  | init => exact le_rfl
  | step _ _ _ ih => dsimp [step];split;exact le_max_left ..;exact ih

theorem cold (h : Valid p η H a t x) (hH : 0≤H) (hc : x.hot=false) : x.b ≤ H := by
  cases h with
  | init => exact hH
  | step h hg z =>
    simp only [step,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt] at hc
    exact hc.2
theorem cold_zero (h : Valid p η H a t x) (hc : x.hot=false) : x.d=0 := by
  induction h with
  | init => rfl
  | @step t x g h hg z ih =>
    have e : x.hot=false := (Bool.or_eq_false_iff.mp hc).1
    simp [step,e,ih e]
theorem dark (h : Valid p η H a t x) (hH : 0≤H) (ho : x.on=false) : x.r ≤ 2*H := by
  cases h with
  | init => simpa [init] using hH
  | step h hg z =>
    simp only [step,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt] at ho
    exact ho.2

theorem total_b (h : Valid p η H a t x) : x.total ≤ x.b := by
  induction h with
  | init => exact le_rfl
  | step _ _ _ ih => exact (add_le_add ih le_rfl).trans (le_max_right ..)

theorem noise (h : Valid p η H a t x) (ho : x.on=false) :
    x.r ≤ x.b+x.e := by
  induction h with
  | init => simp [init]
  | @step t x g h hg z ih =>
    have e : x.on=false := (Bool.or_eq_false_iff.mp ho).1
    have I := ih e
    simp only [step,e,Bool.false_eq_true,if_false]
    apply max_le (add_nonneg (le_max_left ..) (le_max_left ..))
    exact (show x.r+estimate p g z ≤ x.b+g+(x.e+(estimate p g z-g)) by linarith).trans
      (add_le_add (le_max_right ..) (le_max_right ..))

theorem false_alarm (h : Valid p η H false t x) (hH : 0≤H)
    (hc : x.hot=false) (ho : x.on=true) : H ≤ x.e := by
  induction h with
  | init => simp [init] at ho
  | @step t x g h hg z ih =>
    have a : x.hot=false := (Bool.or_eq_false_iff.mp hc).1
    by_cases on : x.on=true
    · simpa only [step,on,if_true] using ih a on
    have off : x.on=false := by simpa using on
    have r : 2*H < max 0 (x.r+estimate p g z) := by simpa [step,off] using ho
    have b := cold (valid_step h hg z) hH hc
    have e := noise h off
    have y : 2*H < x.r+estimate p g z :=
      (lt_max_iff.mp r).resolve_left (by linarith)
    simp only [step,off,Bool.false_eq_true,if_false]
    apply le_trans _ (le_max_right ..)
    rw [b_next] at b
    linarith [(max_le_iff.mp b).2]

theorem lag (h : Valid p η H a t x) (hH : 0≤H) (ho : x.on=false) :
    x.b ≤ H+1+x.r+x.d := by
  induction h with
  | init => simp only [init]; linarith
  | @step t x g h hg z ih =>
    have e : x.on=false := (Bool.or_eq_false_iff.mp ho).1
    by_cases c : x.hot=false
    · have l := cold h hH c
      have u := (abs_le.mp hg).2
      rw [b_next]
      have r := r_nonneg (valid_step h hg z)
      have d := d_nonneg (valid_step h hg z)
      exact max_le (by linarith) (by linarith)
    have hot : x.hot=true := by simpa using c
    simp only [step,hot,e,Bool.not_false,Bool.and_self,if_true]
    have l := ih e
    have r : x.r+estimate p g z ≤ max 0 (x.r+estimate p g z) := le_max_right ..
    have d : x.d-(estimate p g z-g) ≤ max 0 (x.d-(estimate p g z-g)) := le_max_right ..
    apply max_le
    · have hr := r_nonneg (valid_step h hg z)
      have hd := d_nonneg (valid_step h hg z)
      simp only [step,hot,e,Bool.not_false,Bool.and_self,if_true] at hr hd
      linarith
    linarith
theorem dark_bound (h : Valid p η H a t x) (hH : 0≤H) (ho : x.on=false) :
    x.b ≤ 3*H+1+x.d := by linarith [lag h hH ho,dark h hH ho]
#print axioms false_alarm
#print axioms dark_bound
#print axioms cold_zero
end
end Thin