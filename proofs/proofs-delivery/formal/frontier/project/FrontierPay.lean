import IntervalSolver
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Payoff certificates for concatenated, independently hidden terminal columns.
Each block strips off shells and transfers its final column to the next gate. -/
namespace FrontPay
open Finset Paper01.Upper.IntervalSolver
noncomputable section

abbrev RowLabel (h l : ℕ) := Fin (h+1) ⊕ (Fin h × Fin l)
abbrev ColLabel (h l : ℕ) := Fin h × Option (Fin l)

def hit {h l : ℕ} (r : Option (RowLabel h l)) (a : RowLabel h l) : ℚ :=
  if r = some a then 1 else 0

def base {h l : ℕ} (r : Option (RowLabel h l)) : ℚ :=
  hit r (.inl 0) / h

def gate {h l : ℕ} (bit : Bool) (r : Option (RowLabel h l)) (p : Fin (h+1)) : ℚ :=
  if bit = true ∨ p.val < h then hit r (.inl p) else 0

def signed {h l : ℕ} (bit : Bool) (r : Option (RowLabel h l))
    (c : Option (ColLabel h l)) : ℚ :=
  match c with
  | none => base r
  | some (p,t) => base r - hit r (.inl p.castSucc) +
      match t with
      | none => gate bit r p.succ
      | some j => hit r (.inr (p,j))

def pay {h l : ℕ} (bit : Bool) (r : Option (RowLabel h l))
    (c : Option (ColLabel h l)) : ℚ := (1+signed bit r c)/2

@[simp] theorem hit_sum {h l : ℕ} (a : RowLabel h l) :
    ∑ r : RowLabel h l, hit (some r) a = 1 := by simp [hit]

theorem base_sum (h l : ℕ) : ∑ r : RowLabel h l, base (some r) = 1/(h:ℚ) := by
  simp only [base,← sum_div,hit_sum]

/-- On the strong board, each column debit is exactly offset by one credit. -/
theorem strong_sum {h l : ℕ} (c : Option (ColLabel h l)) :
    ∑ r : RowLabel h l, signed true (some r) c = 1/(h:ℚ) := by
  rcases c with _ | ⟨p, j⟩
  · exact base_sum h l
  · cases j <;> simp only [signed,gate,true_or,ite_true,sum_add_distrib,sum_sub_distrib,base_sum,hit_sum]
    all_goals ring

/-- Every weak row averages to zero on the h terminal columns. -/
theorem weak_sum {h l : ℕ} (hh : 0<h) (r : Option (RowLabel h l)) :
    ∑ p : Fin h, signed false r (some (p,none)) = 0 := by
  let f := gate false r
  have tel : f 0 + (∑ p : Fin h, f p.succ) =
      (∑ p : Fin h, f p.castSucc) + f (Fin.last h) :=
    (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have init : f 0 = hit r (.inl 0) := by simp [f,gate,hh]
  have last : f (Fin.last h) = 0 := by simp [f,gate]
  have ca (p : Fin h) : hit r (.inl p.castSucc) = f p.castSucc := by
    simp [f,gate,p.isLt]
  have baseTotal : (∑ _p : Fin h, base r) = hit r (.inl 0) := by
    simp [base]; field_simp
  simp only [signed, ca,sum_add_distrib,sum_sub_distrib,baseTotal]
  change hit r (.inl 0) - (∑ p : Fin h, f p.castSucc) + (∑ p : Fin h, f p.succ) = 0
  rw [init,last] at tel
  linarith

private theorem hit_range {h l : ℕ} (r : Option (RowLabel h l)) (i : RowLabel h l) :
    0 ≤ hit r i ∧ hit r i ≤ 1 := by unfold hit; split <;> norm_num

theorem unit {h l : ℕ} (hh : 0<h) (bit : Bool) (r : Option (RowLabel h l))
    (c : Option (ColLabel h l)) : pay bit r c ∈ Set.Icc (0:ℚ) 1 := by
  have hn : (1:ℚ) ≤ h := by exact_mod_cast hh
  have br : 0 ≤ base r ∧ base r ≤ 1 := by
    have t := hit_range r (.inl 0)
    constructor
    · exact div_nonneg t.1 (by positivity)
    · unfold base
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have bh : ∀ a : RowLabel h l, a ≠ .inl 0 → base r + hit r a ≤ 1 := by
    intro a ha
    by_cases h0 : r = some (.inl 0)
    · have he : r ≠ some a := by simpa [h0] using Ne.symm ha
      simpa [hit,he] using br.2
    · simpa [base,hit,h0] using (hit_range r a).2
  rcases c with _ | ⟨p, t⟩
  · simp only [pay,signed,Set.mem_Icc]; constructor <;> linarith [br.1,br.2]
  have deb := hit_range r (.inl p.castSucc)
  have bound (z : ℚ) (lo : 0 ≤ z) (hi : base r + z ≤ 1) :
      (1+(base r - hit r (.inl p.castSucc) + z))/2 ∈ Set.Icc (0:ℚ) 1 := by
    constructor <;> linarith [br.1,deb.1,deb.2]
  cases t with
  | some j => exact bound _ (hit_range _ _).1 (bh _ (by simp))
  | none =>
    change (1+(base r-hit r (.inl p.castSucc)+gate bit r p.succ))/2 ∈ Set.Icc (0:ℚ) 1
    unfold gate
    split
    · apply bound _ (hit_range _ _).1
      apply bh
      intro he
      have he' : p.succ = (0:Fin (h+1)) := Sum.inl.inj he
      exact (Fin.succ_ne_zero _) he'
    · exact bound _ le_rfl (by simpa using br.2)

private def uniformImage {X P : Type*} [Fintype X] [Fintype P] [Nonempty P]
    (f : P → X) : Mix X := by
  classical
  refine ⟨fun x => ∑ i : P, if f i = x then (1:ℝ)/Fintype.card P else 0, ?_, ?_⟩
  · intro i; positivity
  · rw [sum_comm]; simp [Fintype.card_ne_zero]

private theorem uniform_mean {X P : Type*} [Fintype X] [Fintype P] [Nonempty P]
    (f : P → X) (g : X → ℝ) :
    mean (uniformImage f) g = (∑ i:P, g (f i))/Fintype.card P := by
  classical
  simp only [mean,uniformImage,sum_mul]
  rw [sum_comm]
  simp [ite_mul,← mul_sum,div_eq_inv_mul]

def count (h l : ℕ) := h+1+h*l

theorem value_separation {I J : Type*} [Fintype I] [Fintype J]
    {h l : ℕ} (hh : 0<h)
    (rows : I → Option (RowLabel h l)) (cols : J → Option (ColLabel h l))
    (represent : RowLabel h l → I) (term : Fin h → J)
    (hr : ∀ a, rows (represent a) = some a)
    (hc : ∀ p, cols (term p) = some (p,none)) :
    let A := fun b i j => (pay b (rows i) (cols j) : ℝ)
    gameValue (A false) + 1 / (2*(h:ℝ)*(count h l)) ≤ gameValue (A true) := by
  classical
  let : NeZero h := ⟨hh.ne'⟩
  let A := fun b i j => (pay b (rows i) (cols j) : ℝ)
  let x := uniformImage represent
  let y := uniformImage term
  have card : Fintype.card (RowLabel h l) = count h l := by simp [RowLabel,count]
  have cp : 0 < (count h l:ℝ) := by unfold count; positivity
  have hp : 0 < (h:ℝ) := by positivity
  have u (b : Bool) (i : I) (j : J) : A b i j ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨a,c⟩ := unit hh b (rows i) (cols j)
    dsimp [A]
    exact ⟨by exact_mod_cast a,by exact_mod_cast c⟩
  have weak : upper (A false) y (1/2) := by
    intro i
    unfold y
    rw [uniform_mean]
    have sums : (∑ p : Fin h, (signed false (rows i) (some (p,none)):ℝ)) = 0 := by
      exact_mod_cast weak_sum hh (rows i)
    simp only [A,hc,pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
      ← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,sums,add_zero]
    field_simp; norm_num
  have strong : lower (A true) x (1/2+1/(2*(h:ℝ)*(count h l))) := by
    intro j
    unfold x
    rw [uniform_mean]
    have sums : (∑ r : RowLabel h l, (signed true (some r) (cols j):ℝ)) = 1/(h:ℝ) := by
      have e := congrArg (fun q : ℚ => (q:ℝ)) (strong_sum (cols j))
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using e
    simp only [A,hr,pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
      ← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sums,card]
    field_simp
    linarith
  have low : lower (A false) x 0 := fun j => by
    simpa using mean_mono x (fun i => (u false i j).1)
  have high : upper (A true) y 1 := fun i => by
    simpa using mean_mono y (fun j => (u true i j).2)
  dsimp only
  linarith [(bounds_value low weak).2,(bounds_value strong high).1]

end
end FrontPay
