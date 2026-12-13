import J5State
import V2Converse
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable {K : Finset (Cell n)} {t : DT n} {η L l : ℝ}

def bill (p : Cell n → Prop) : DT n → Board n → ℝ
  | .done _, _ => 0
  | .read c a b, A => flag (p c) + if A c then bill p a A else bill p b A

theorem paid (p : Cell n → Prop) (t : DT n) (A : Board n) : 0 ≤ bill p t A := by
  induction t with
  | done => exact le_rfl
  | read c a b ha hb => rw [bill];apply add_nonneg (flag_nn _);split <;> assumption

theorem total {I : Type} [Fintype I] (p : I → Cell n → Prop)
    (price : ∀ c, ∑ i, flag (p i c) ≤ 1)
    (ok : Ok K N t) (A : Board n) :
    (∑ i, bill (p i) t A) ≤ N := by
  induction ok with
  | done => simp [bill]
  | @read _ _ c _ _ _ _ _ hl hr =>
    simp only [bill,sum_add_distrib,Nat.cast_succ]
    cases A c <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith [price c]

def localInput (G : Hidden k J → Board n) (p : Cell n → Prop) :=
  ∀ c, (¬p c → ∃ b, ∀ z, G z c = b) ∧
    (p c → ∃ i j, ∃ f : ℝ → Bool, ∀ z, G z c = f (observe j (z i)))

def net (G : Hidden k J → Board n) (p : Cell n → Prop) (t : DT n) (η L l : ℝ)
    (z : Hidden k J) :=
  η*S z * eval t (G z) - 2*η/L * (negS z * ((L-l)+bill p t (G z)))

theorem terminate (D : State k J) (F : Hidden k J → ℝ) (v : ℝ)
    (h : ∀ z, F z ≤ v * S z) (hv : |v| ≤ η) (hl : 0 ≤ l) :
    (law D).E F ≤ cap D η l := by
  refine ((law D).mono h).trans ?_
  rw [Law.smul,mean,cap]
  have a := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at a
  have p : 0 < width J := width_pos
  nlinarith [sq_nonneg (v/2-mu D),non D,show 0 ≤ 2*l/width J by positivity]

omit [Nonempty J] [Fintype J] in
theorem last (G : Hidden k J → Board n) (p : Cell n → Prop) (ok : Ok K N t)
    (hp : 0 < η) (hL : 0 < L)
    (h : ∀ z, l ≤ bill p t (G z)) (z : Hidden k J) :
    net G p t η L l z ≤ η*S z := by
  have a : 2*η * negS z ≤ 2*η/L * (negS z * ((L-l)+bill p t (G z))) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    have e := mul_le_mul_of_nonneg_left (h z) (show 0 ≤ η*negS z from
      mul_nonneg hp.le (le_max_right _ _))
    linarith
  have b := (abs_le.mp (ok.bounded (G z)))
  unfold net
  rcases le_total 0 (S z) with e|e
  · have hz : negS z = 0 := max_eq_right (by linarith)
    rw [hz];linarith [mul_le_of_le_one_right (mul_nonneg hp.le e) b.2]
  · have hz : negS z = -S z := max_eq_left (by linarith)
    rw [hz] at a ⊢
    linarith [mul_le_mul_of_nonpos_left b.1 (mul_nonpos_of_nonneg_of_nonpos hp.le e)]

theorem bellman (G : Hidden k J → Board n) (p : Cell n → Prop) (loc : localInput G p)
    (ok : Ok K N t) (hp : 0 < η) (hL : 0 < L)
    (D : State k J) (hl : 0 ≤ l) (hu : l ≤ L) :
    (law D).E (net G p t η L l) ≤ cap D η l := by
  induction ok generalizing D l with
  | @done K N v h =>
    apply terminate D _ (η*v) _ _ hl
    · intro z;rw [net,bill,eval]
      have e : 0 ≤ negS z := le_max_right _ _
      have a : 0 ≤ L-l := by linarith
      linarith [show 0 ≤ 2*η/L*(negS z*(L-l)) by positivity]
    · rw [abs_mul,abs_of_pos hp];exact mul_le_of_le_one_right hp.le h
  | @read K N c a b hc ha hb ia ib =>
    by_cases hit : p c
    · by_cases h : 1 ≤ l
      · obtain ⟨i,j,f,e⟩ := (loc c).2 hit
        apply one D i j
        intro R hr
        obtain ⟨x,hx⟩ := certain hr
        have eq (z : Hidden k J) (hz : 0 < (law R).wt z) : G z c = f x := by
          rw [e,hx z hz]
        have a1 := ia R (by linarith : 0 ≤ l-1) (by linarith)
        have a2 := ib R (by linarith : 0 ≤ l-1) (by linarith)
        cases answer : f x
        · apply le_trans _ a2;apply Law.mono_on
          intro z hz
          simp only [net,eval,bill,eq z hz,answer,flag_yes hit,Bool.false_eq_true,if_false]
          exact le_of_eq (by ring)
        · apply le_trans _ a1;apply Law.mono_on
          intro z hz
          simp only [net,eval,bill,eq z hz,answer,flag_yes hit,if_true]
          exact le_of_eq (by ring)
      · refine terminate D _ η (last G p (.read hc ha hb) hp hL ?_) (abs_of_pos hp).le hl
        intro z
        rw [bill,flag_yes hit]
        split <;> linarith [paid p a (G z),paid p b (G z)]
    · obtain ⟨w,hw⟩ := (loc c).1 hit
      cases w
      · apply le_trans _ (ib D hl hu)
        apply Law.mono;intro z
        simp [net,bill,eval,hw,flag_no hit]
      · apply le_trans _ (ia D hl hu)
        apply Law.mono;intro z
        simp [net,bill,eval,hw,flag_no hit]

#print axioms bellman
end
end J5Hard