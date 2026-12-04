import FrontCert
import FrontGrid
import FrontTwoRate

/-! A history contains only observed payoff vectors and the strategies
whose supports were scanned. Centers depend solely on the prefix. -/
namespace Paper01.FrontHistory
open Finset Paper01.Upper Paper01.Upper.IntervalSolver DensePotential
noncomputable section
variable {n : ℕ}

structure Hist (n : ℕ) where
  xs : ℕ → Mix (Fin n)
  ys : ℕ → Mix (Fin n)
  rowPay : ℕ → Fin n → ℝ
  colPay : ℕ → Fin n → ℝ

def pure (n : ℕ) [NeZero n] : Mix (Fin n) :=
  ⟨_,single_mem_stdSimplex ℝ (0 : Fin n)⟩

def empty (n : ℕ) [NeZero n] : Hist n :=
  ⟨fun _ => pure n,fun _ => pure n,fun _ _ => 0,fun _ _ => 0⟩

def put (h : Hist n) (t : ℕ) (ex ey : Mix (Fin n)) (rows cols : Fin n → ℝ) : Hist n :=
  ⟨Function.update h.xs t ex,Function.update h.ys t ey,
    Function.update h.rowPay t rows,Function.update h.colPay t cols⟩

def Prefix (i : ℕ) (h h' : Hist n) : Prop :=
  ∀ j < i, h.xs j = h'.xs j ∧ h.ys j = h'.ys j ∧
    h.rowPay j = h'.rowPay j ∧ h.colPay j = h'.colPay j

theorem put_prefix (i : ℕ) (h : Hist n) (ex ey : Mix (Fin n)) (r c : Fin n → ℝ) :
    Prefix i h (put h i ex ey r c) := by
  intro j hj
  simp [put,Function.update_of_ne hj.ne]

def center [NeZero n] (scores : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ) : Mix (Fin n) := by
  classical
  let K := feasible scores (range t) b
  exact if h : K.Nonempty then
    ⟨selectCenter (potentialDepth n) K,(selectCenter_spec scores _ _ b h).1.1⟩
    else pure n

theorem center_spec [NeZero n] (scores : ℕ → Fin n → ℝ) (t : ℕ) (b : ℝ)
    (h : (feasible scores (range t) b).Nonempty) :
    (center scores t b).val ∈ feasible scores (range t) b ∧
      ∀ z ∈ feasible scores (range t) b, potential (potentialDepth n) (center scores t b).val ≤
        potential (potentialDepth n) z := by
  simpa [center,h] using selectCenter_spec scores (range t) (potentialDepth n) b h

theorem center_congr [NeZero n] {A B : ℕ → Fin n → ℝ} {t : ℕ} {b : ℝ}
    (h : ∀ j<t, A j = B j) : center A t b = center B t b := by
  have eq : feasible A (range t) b = feasible B (range t) b := by
    ext z
    constructor <;> intro hz <;> refine ⟨hz.1,fun i hi => ?_⟩
    · rw [←h i (mem_range.mp hi)]; exact hz.2 i hi
    · rw [h i (mem_range.mp hi)]; exact hz.2 i hi
  classical
  apply Subtype.ext
  by_cases hn : (feasible A (range t) b).Nonempty
  · have hn' := eq ▸ hn
    simp [center,hn',eq]
  · have hn' : ¬ (feasible B (range t) b).Nonempty := eq ▸ hn
    simp [center,hn,hn']

def Xscores (h : Hist n) (t : ℕ) (i : Fin n) := -h.rowPay t i
def Xcenter [NeZero n] (h : Hist n) (t : ℕ) (hi : ℝ) := center (Xscores h) t (-hi)
def Ycenter [NeZero n] (h : Hist n) (t : ℕ) (lo : ℝ) := center h.colPay t lo

theorem prefix_centers [NeZero n] {h h' : Hist n} {i : ℕ} (p : Prefix i h h') (hi lo : ℝ) :
    Xcenter h i hi = Xcenter h' i hi ∧ Ycenter h i lo = Ycenter h' i lo := by
  constructor <;> apply center_congr <;> intro j hj
  · funext k
    simp [Xscores,(p j hj).2.2.1]
  · exact (p j hj).2.2.2

def reply? [NeZero n] (h : Hist n) (t : ℕ) (v e : ℝ) : Option (Reply (Fin n) (Fin n)) :=
  FrontCert.reply? (T:=Fin t) (v-e) (v+e) (fun j => h.xs j.val) (fun j => h.ys j.val)
    (fun j => h.rowPay j.val) (fun j => h.colPay j.val)

def output [NeZero n] (h : Hist n) (t : ℕ) (v e : ℝ) : Reply (Fin n) (Fin n) :=
  (reply? h t v e).getD (.inl (pure n))

def Observed (A : Fin n → Fin n → ℝ) (h : Hist n) (t : ℕ) : Prop :=
  ∀ j<t, (∀ i, h.rowPay j i = mean (h.ys j) (A i)) ∧
    (∀ k, h.colPay j k = mean (h.xs j) (fun i => A i k))

theorem nonempty_of_none [NeZero n] {h : Hist n} {t : ℕ} {v e : ℝ}
    (no : reply? h t v e = none) :
    (feasible (Xscores h) (range t) (-(v+e))).Nonempty ∧
    (feasible h.colPay (range t) (v-e)).Nonempty := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (FrontCert.reply_none_iff ..).mp no
  constructor
  · refine ⟨x.val,x.property,fun i hi => ?_⟩
    have hg := hx ⟨i,mem_range.mp hi⟩
    change v+e ≤ mean x (h.rowPay i) at hg
    simpa [mean,Xscores,neg_mul,sum_neg_distrib,mul_comm] using neg_le_neg hg
  · refine ⟨y.val,y.property,fun i hi => ?_⟩
    have hg := hy ⟨i,mem_range.mp hi⟩
    simpa [mean,mul_comm] using hg

theorem output_good [NeZero n] {A : Fin n → Fin n → ℝ} {h : Hist n} {t : ℕ} {v e : ℝ}
    (obs : Observed A h t) (has : reply? h t v e ≠ none) :
    FrontGrid.Good A v e (output h t v e) := by
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp has
  have cert := FrontCert.reply_sound (T:=Fin t) A (v-e) (v+e) (fun j => h.xs j.val)
    (fun j => h.ys j.val) (fun j => h.rowPay j.val) (fun j => h.colPay j.val)
    (fun j => (obs j.val j.isLt).1) (fun j => (obs j.val j.isLt).2) hr
  rw [output,hr]
  cases r <;> exact cert

end
end Paper01.FrontHistory
