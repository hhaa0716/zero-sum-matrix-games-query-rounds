import Q5Charge

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

theorem On.random {S : Grid n J → Prop} {p : Grid n J → ℝ} {f : Grid n J → X → ℝ} [Fintype I] {μ : I → ℝ} (hp : Prob μ) (P : I → Plan n J r X)
    (h : ∀ a,S a → E μ (fun i => f a ((P i).out a) + c*paid (P i).ask a r) ≤ p a) :
    On S r c p f := by
  intro w hw hs
  let F a i := f a ((P i).out a) + c*paid (P i).ask a r
  have z : E μ (fun i => E w (fun a => F a i)) ≤ E w p := by
    rw [←exchange w μ F]
    apply sum_le_sum
    intro a _
    by_cases y : w a = 0
    · simp [y]
    exact mul_le_mul_of_nonneg_left (h a (hs a y)) (hw a)
  have ex : ∃ i,0<μ i := by
    by_contra! h0
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) (hp.2 ▸ sum_nonpos (s:=univ) fun i _ => h0 i)
  obtain ⟨i,hi⟩ := ex
  by_contra! bad
  apply z.not_gt
  nth_rw 1 [←E_const hp (E w p)]
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (bad (P j)).le (hp.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (bad (P i)) hi⟩


namespace Tuning
variable (s : Tuning T)
def drift (w : ℝ) := s.low + s.P*shrink s.L + s.c*s.m + w*(64/s.m)
theorem idle (w : ℝ) (wp : 0 ≤ w) : s.low ≤ s.drift w := by
  have y := mul_nonneg s.pp.le (shrink_pos s.L).le
  have cp := s.cp
  have mp := s.mp
  unfold drift
  linarith only [y,show 0≤s.c*s.m by positivity,show 0 ≤ w*(64/s.m) by positivity]

def estimate (v : Meter t) (z x : ℝ) : {y : ℝ // y≤2} :=
  ⟨min (2:ℝ) (v.cur+x-z),min_le_left _ _⟩

theorem pilot (hJ : 0<J) (hK : 0<K) (i : Label n) (v : Meter t) (y : v.kept=false)
    (F : ℕ → Path n K) (Z : ℕ → ℝ) (S : Grid n J → Prop)
    (z : ∀ a,S a → ∀ j ≤ t, center (board a) (F j) = Z j)
    (w : Grid n J → ℝ) (ww : ∀ a,0 ≤ w a) (u : ℝ) :
    On S 1 s.c (fun a => s.price (board a) F i v (w a) u + s.drift (w a))
      (fun a (x : {y : ℝ // y≤2}) => s.trial (board a) F i v (w a) x.val) := by
  choose A sc obs using fun d : Fin s.m → Fin K => read_batch (J:=J) (F t) i d
  let P (d) : Plan n J 1 {y : ℝ // y≤2} :=
    ⟨(A d).ask,fun a => estimate v (level (Z t) i) ((A d).out a),(A d).step,
      fun a b e => by rw [(A d).obs a b e]⟩
  let p := tuple s.m (uniform K)
  have hp : Prob p := iid_prob (uniform_prob hK) _
  apply On.random hp P
  intro a ha
  let B := board a
  let f := fun j => score B (F t j) i
  let h := level (Z t) i
  let D := tally B F i 0 v.start
  let G := tally B F i v.start t
  let e := v.cur-G
  have hf (j) : f j ∈ Set.Icc (0:ℝ) 1 := score_ok hJ _ _ _
  have hn : 0 ≤ h := by
    have k : center (board a) (F t) ∈ Set.Icc (0:ℝ) 1 :=
      avg_ok (uniform_prob hK) (fun _ => play_ok hJ _ _)
    rw [z a ha _ le_rfl] at k
    exact ite_nonneg k.1 (sub_nonneg.mpr k.2)
  have range' (d : Fin s.m → Fin K) :
      ((P d).out a).val = v.cur + Batch2.empirical (bag d) f - h := by
    have avg : Batch2.empirical (bag d) f ≤ 1 := by
      rw [emp_eq,div_le_one (Nat.cast_pos.mpr s.mp)]
      exact (sum_le_sum (s:=univ) (fun j _ => (hf (d j)).2)).trans (by simp)
    dsimp only [P,estimate]
    rw [obs]
    exact min_eq_right (by change v.cur + Batch2.empirical (bag d) f - h ≤ _
                           linarith [v.guard])
  have G' : tally B F i v.start (t+1) = G + (E (uniform K) f - h) := by
    rw [tally_next B F i v.le,dev,show center B (F t) = Z t from z a ha _ le_rfl]
  have val (d : Fin s.m → Fin K) :
      s.trial (board a) F i v (w a) ((P d).out a).val =
      w a*(max 0 D + 64*(e+(Batch2.empirical (bag d) f-E (uniform K) f))^2+s.d)+
        s.tax v (i ∈ hot t B F) + s.low + s.P*shrink s.L := by
    rw [range']
    change s.trial B _ _ _ _ _ = _
    simp only [trial,excess,Bool.false_eq_true,if_false,G']
    unfold e D
    ring
  have mx := pilot_second (uniform_prob hK) hf s.mp e
  change E p _ ≤ _ at mx
  simp only [val]
  rw [E_add,E_add,E_add,E_add,E_mul,E_add,E_add,E_mul]
  simp only [E_const hp]
  have cq : E p (fun d => s.c*(paid (P d).ask a 1:ℝ)) ≤ s.c*s.m :=
    (E_mono hp (fun d => mul_le_mul_of_nonneg_left (sc d a) s.cp.le)).trans_eq (E_const hp _)
  have old : s.price (board a) F i v (w a) u =
      w a*(max 0 D + 64*e^2+s.d)+s.tax v (i ∈ hot t B F) := by
    simp only [price,backup,excess,y,Bool.false_eq_true,if_false,e,D,G,B]
    ring
  rw [old,drift]
  rw [show (64:ℝ)/s.m = 64*(1/s.m) by ring]
  linarith only [cq,mul_le_mul_of_nonneg_left mx (ww a)]

#print axioms pilot
end Tuning
end
end Review

