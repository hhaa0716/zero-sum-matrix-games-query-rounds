import PriRaw
import PriSigns
import PriDivision
import PriShrink
import PriSize
import PriCap

open Finset Real Polynomial
namespace Pri
noncomputable section

theorem raw {L : ℕ} {s r D : ℝ}
    (hbig : 10^6 ≤ D) (hd : D ≤ (L:ℝ)) (hs : 0 < s)
    (hr : exp 12000 * L / D * s ≤ r) :
    ∃ (ι : Type) (_inst : Fintype ι), Nonempty (Raw ι L s r D) := by
  obtain ⟨v,hv,hv1,hvL,sm,big⟩ := radii hbig hd hs hr
  obtain ⟨ι,m,b,w,hb,hw,h⟩ := outer L hv hv1 (exp_pos 8000)
  let d := ⌈D/1000⌉₊
  have dlo : D/1000 ≤ (d:ℝ) := Nat.le_ceil _
  have dhi : (d:ℝ) ≤ D/1000+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ D/1000)).le
  obtain ⟨a,ha,ha',ht⟩ := near d
  have hb' (j : ι) := c32.trans (hb j).1
  have hw' := hw.trans (exp_le_exp.mpr hvL)
  let V (j : ι) := w j / ∏ k, (1 - b j / a k)
  let U (i : Fin (d+1)) := (Lagrange.basis univ a i).eval 0 -
    ∑ j, V j * (Lagrange.basis univ a i).eval (b j)
  have e : ∑ j, |V j| * |b j| ^ 12 ≤ exp (-6*D) :=
    tail hbig dlo b w a ha' (fun j => (hb j).1) hw'
  have cap : ∑ j, |V j| ≤ 1 := calc
    _ ≤ ∑ j, |V j| * |b j|^12 := sum_le_sum (fun j _ =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ <| show 1 ≤ |b j| by linarith [hb' j]))
    _ ≤ _ := e.trans (exp_le_one_iff.mpr (by linarith))
  have ha16 (i) : |a i| ≤ 16 := abs_le.mpr ⟨(ha' i).1,by linarith [(ha' i).2]⟩
  have hb16 (j) : 16 < |b j| := by linarith [hb' j]
  refine ⟨Fin (d+1) ⊕ ι, inferInstance, ⟨⟨Sum.elim a b, Sum.elim U V, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro (i|j)
    · exact (mul_le_mul_of_nonneg_left (ha16 i) hs.le).trans sm
    · exact (mul_le_mul_of_nonneg_left (hb j).2 hs.le).trans big
  · rintro (i|j)
    · exact Or.inl (ha' i).2
    · exact Or.inr (hb16 j)
  · intro k hk
    have hq := combined a ha ha' b w hb' L h ((X:ℝ[X])^k) (by simpa using hk)
    rw [Fintype.sum_sum_type]
    simpa only [eval_pow,eval_X,Sum.elim_inl,Sum.elim_inr,U,V] using hq
  · rw [Fintype.sum_sum_type]
    exact (add_le_add le_rfl cap).trans (inner_cap a ha ha' ht b w hb' hw' dhi hbig)
  · rw [Fintype.sum_sum_type]
    have g (i) : off (a i) = 0 := if_neg (not_lt.mpr (ha16 i))
    have f (j) : off (b j) = |b j|^12 := if_pos (hb16 j)
    simp only [Sum.elim_inl,Sum.elim_inr,g,f,mul_zero,sum_const_zero,zero_add]
    exact e

end
end Pri

namespace Matched.Center
open Pri

theorem priors {L : ℕ} {s r θ x D : ℝ}
    (hs : 0 < s) (hx : 0 < x) (hD : D = log (2+x)) (hbig : 10^6 ≤ D)
    (hd : D ≤ (L:ℝ)) (ht : θ ≤ exp (-D/10)) (hr : exp 12000 * L / D * s ≤ r) :
    ∃ (ι : Type) (_inst : Fintype ι), Nonempty (Prior ι L s r θ x) := by
  obtain ⟨ι,m,⟨R⟩⟩ := raw hbig hd hs hr
  have pos : 0 < ∑ i, |R.w i| := by
    have e := R.matched 0 (Nat.zero_le _)
    simp at e
    exact lt_of_lt_of_le (by rw [e];norm_num : 0 < ∑ i, R.w i) (sum_le_sum fun i _ => le_abs_self _)
  have ht' : θ ≤ 1 / (∑ i, |R.w i|) := by
    refine ht.trans ?_
    rw [neg_div,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) pos).mpr R.cap
  have hrpos : 0 < r := by
    have h : 0 < D := by linarith
    have hL := h.trans_le hd
    exact lt_of_lt_of_le (by positivity) hr
  obtain ⟨p,q,hp,hq,hu,hv,hm⟩ := normalize R.b R.w L R.matched s θ ht'
  exact ⟨Option ι,inferInstance,raw_law R hs hx hD hbig hrpos p q hp hq hu hv hm⟩

#print axioms priors
end Matched.Center
