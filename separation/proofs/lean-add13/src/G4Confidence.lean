import G4Cost

/-! Confidence lower bound for adaptive strategies with observed actions.
The entropy accounting is summed over alternatives before any conditioning:
each pure probe is informative for exactly one alternative, even under revisits. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset Real
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {s ρ : ℝ}

def pad (strat : Strategy n) (s ρ : ℝ) (b : ℕ) (h : Past n) (i : Fin n) :=
  ρ + (1 - scoreSign strat (alt i s) s b h)

def signStep (strat : Strategy n) (s ρ : ℝ) (b : ℕ) (h : Past n) (i : Fin n) (c : Cell n) :=
  ((1 + alt i s c.1 c.2)/2) * pad strat s ρ b ((c,1)::h) i +
  ((1 - alt i s c.1 c.2)/2) * pad strat s ρ b ((c,-1)::h) i

theorem pad_step (strat : Strategy n) (s ρ : ℝ) (b : ℕ) (h : Past n) (i : Fin n) :
    pad strat s ρ (b+1) h i = E (move (strat h)) (signStep strat s ρ b h i) := by
  unfold pad
  rw [scoreSign]
  let z : Cell n → ℝ := fun c => ((1 + alt i s c.1 c.2)/2) * scoreSign strat (alt i s) s b ((c,1)::h) +
    ((1 - alt i s c.1 c.2)/2) * scoreSign strat (alt i s) s b ((c,-1)::h)
  have eq : signStep strat s ρ b h i = fun c => ρ + (1-z c) := by
    funext c
    unfold z signStep pad
    ring
  rw [eq,E_add _ (fun _ => ρ) (fun c => 1 - z c),E_sub _ (fun _ => 1) z,E_const (move_ok (strat h)),E_const (move_ok (strat h))]

theorem pad_bound (strat : Strategy n) (hs : 0<s) (hu : s<1/2) (b : ℕ) (h : Past n) (i : Fin n) :
    ρ ≤ pad strat s ρ b h i := by
  induction b generalizing h with
  | zero => simp only [pad,scoreSign]; split <;> linarith
  | succ b ih =>
    rw [pad_step]
    apply le_trans (E_const (move_ok (strat h)) ρ).ge
    apply E_mono (move_ok (strat h))
    intro c
    obtain ⟨a,d⟩ := alt_range i c.1 c.2 hs hu
    obtain ⟨u,v,w,_⟩ := sign_law a.le d.le
    unfold signStep
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih _) u)
      (mul_le_mul_of_nonneg_left (ih _) v))
    rw [← add_mul,w,one_mul]

theorem sum_pad (strat : Strategy n) (hs : 0<s) (hu : s<1/2) (hp : 0<ρ) (hr : ρ≤1/3)
    (b : ℕ) (h : Past n) :
    3*log ρ - 3*s^2*b ≤ ∑ i, log (pad strat s ρ b h i) := by
  induction b generalizing h with
  | zero =>
    have r : log ρ ≤ 0 := log_nonpos hp.le (by linarith)
    have e (i : Fin n) : (strat h).1.val i * (3 * log ρ) ≤ log (pad strat s ρ 0 h i) := by
      simp only [pad,scoreSign]
      split
      next hi =>
        rw [sub_self,add_zero]
        linarith only [mul_le_mul_of_nonpos_right (leaf_mass _ _ hs hi) r]
      next =>
        exact (mul_nonpos_of_nonneg_of_nonpos ((strat h).1.property.1 i)
          (by linarith : 3*log ρ ≤ 0)).trans (log_nonneg (by linarith))
    have g := sum_le_sum (s:=univ) (fun i _ => e i)
    rw [← sum_mul,(strat h).1.property.2,one_mul] at g
    simpa only [Nat.cast_zero,mul_zero,sub_zero] using g
  | succ b ih =>
    let L := fun a : Past n => fun i => log (pad strat s ρ b a i)
    let f := fun c : Cell n => fun i =>
      (L ((c,1)::h) i + L ((c,-1)::h) i)/2 - (if c.1=i then 3*s^2 else 0)
    have a (i : Fin n) :
        E (move (strat h)) (fun c => f c i) ≤ log (pad strat s ρ (b+1) h i) := by
      rw [pad_step]
      have pp (c : Cell n) : 0 < pad strat s ρ b ((c,1)::h) i :=
        hp.trans_le (pad_bound strat hs hu _ _ i)
      have pm (c : Cell n) : 0 < pad strat s ρ b ((c,-1)::h) i :=
        hp.trans_le (pad_bound strat hs hu _ _ i)
      have hv (c : Cell n) : 0 < signStep strat s ρ b h i c := by
        have x := alt_range i c.1 c.2 hs hu
        have y : 0 < 1 + alt i s c.1 c.2 := by linarith [x.1]
        have z : 0 < 1 - alt i s c.1 c.2 := by linarith [x.2]
        have := pp c
        have := pm c
        unfold signStep
        positivity
      refine le_trans (E_mono (move_ok (strat h)) ?_) (move_log _ hv)
      intro c
      apply le_trans _ (sign_log (alt_range i c.1 c.2 hs hu) (pp c) (pm c))
      unfold f L
      linarith only [alt_log i c.1 c.2 hs hu]
    have hsumm (c : Cell n) :
        3*log ρ - 3*s^2*((b:ℝ)+1) ≤ ∑ i, f c i := by
      unfold f
      rw [sum_sub_distrib,← sum_div,sum_add_distrib]
      have e : ∑ i : Fin n, (if c.1=i then 3*s^2 else 0) = 3*s^2 := by simp
      rw [e]
      unfold L
      linarith only [ih ((c,1)::h),ih ((c,-1)::h)]
    have z := sum_le_sum (s:=univ) (fun i _ => a i)
    rw [← E_sum] at z
    rw [Nat.cast_succ]
    exact le_trans (E_const (move_ok (strat h)) _).ge
      ((E_mono (move_ok (strat h)) hsumm).trans z)

theorem confidence (hn : 100 ≤ n) (strat : Strategy n) (b : ℕ) (hs : 0<s) (hu : s<1/2)
    (hp : 0<ρ) (hr : ρ≤1/3)
    (good : ∀ i : Fin n, 1-ρ ≤ scoreSign strat (alt i s) s b []) :
    (n:ℝ)/s^2 * Real.log (1/ρ) ≤ 15*b := by
  have e (i : Fin n) : log (pad strat s ρ b [] i) ≤ log 2 + log ρ := by
    rw [← log_mul (by norm_num) hp.ne']
    exact log_le_log (hp.trans_le (pad_bound strat hs hu b [] i))
      (by unfold pad; linarith only [good i])
  have g := (sum_pad strat hs hu hp hr b []).trans (sum_le_sum (s:=univ) (fun i _ => e i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  have x : 1 ≤ log (1/ρ) :=
    (show (1:ℝ) ≤ log 3 by linarith [log_three_gt_d9]).trans
      (log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith)))
  have v : log (1/ρ) = -log ρ := by rw [one_div,log_inv]
  have nn : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have w : 0 ≤ (4*(n:ℝ)-15) * (log (1/ρ)-1) :=
    mul_nonneg (by linarith) (by linarith)
  rw [v] at w ⊢
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<s^2)).mpr
  linarith only [g,w,nn,mul_le_mul_of_nonneg_left
    (show log 2 ≤ 7/10 by linarith [log_two_lt_d9]) (Nat.cast_nonneg n)]

#print axioms pad_bound
#print axioms sum_pad
#print axioms confidence
end
end Review.Manuscript.Observed
