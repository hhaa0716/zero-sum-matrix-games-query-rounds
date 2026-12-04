import FrontGame
import FrontBitRegular
import FrontBitCell

/-! A maximin certificate for the exact values on the publicly grouped
hidden-prefix family. Bounding the security of each row strategy avoids
constructing a dual strategy. -/
namespace Paper01.TightFamilyValue
open FrontEncoding FrontPay Upper.IntervalSolver Finset
noncomputable section
open scoped Classical
private theorem signed_mean {I : Type*} [Fintype I] {h l : ℕ}
    (x : Mix I) (rows : I → Option (RowLabel h l)) (c : Option (ColLabel h l)) :
    mean x (fun i => (pay true (rows i) c : ℝ)) =
      (1 + mean x (fun i => (signed true (rows i) c : ℝ))) / 2 := by
  simp only [mean,pay,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
    mul_div_assoc',mul_add,←sum_div,sum_add_distrib,mul_one,x.property.2]

private def charge {I : Type*} [Fintype I] {h l : ℕ}
    (x : Mix I) (rows : I → Option (RowLabel h l)) (a : RowLabel h l) :=
  mean x (fun i => (hit (rows i) a : ℝ))

private theorem total_charge {I : Type*} [Fintype I] {h l : ℕ}
    (x : Mix I) (rows : I → Option (RowLabel h l)) :
    ∑ a, charge x rows a ≤ 1 := by
  simp only [charge,mean]
  rw [sum_comm,←x.property.2]
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  suffices H : (∑ a : RowLabel h l, (hit (rows i) a:ℝ)) ≤ 1 by
    simpa using mul_le_mul_of_nonneg_left H (x.property.1 i)
  cases hv : rows i with
  | none => simp [hit]
  | some a =>
    rw [sum_eq_single a]
    · simp [hit]
    · intro b _ hb
      simp [hit,Ne.symm hb]
    · simp

private theorem expected_base {I : Type*} [Fintype I] {h l : ℕ}
    (x : Mix I) (rows : I → Option (RowLabel h l)) :
    mean x (fun i => (base (rows i) : ℝ)) = charge x rows (.inl 0)/h := by
  simp only [mean,base,charge,Rat.cast_div,Rat.cast_natCast,mul_div_assoc',sum_div]

private theorem expected_step {I : Type*} [Fintype I] {h l : ℕ}
    (x : Mix I) (rows : I → Option (RowLabel h l))
    (p : Fin h) (c : Option (Fin l)) :
    mean x (fun i => (signed true (rows i) (some (p,c)) : ℝ)) =
      charge x rows (.inl 0)/h - charge x rows (.inl p.castSucc) +
        charge x rows (match c with | none => .inl p.succ | some j => .inr (p,j)) := by
  rw [←expected_base]
  cases c <;> simp [signed,gate,charge,mean,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

private theorem strong_cap {I J : Type*} [Fintype I] [Fintype J] {h l : ℕ} (hh : 0<h)
    (rows : I → Option (RowLabel h l)) (cols : J → Option (ColLabel h l))
    (cover : Function.Surjective cols)
    (x : Mix I) (v : ℝ) (valid : lower (fun i j => (pay true (rows i) (cols j):ℝ)) x v) :
    v ≤ 1/2 + 1/(2*(h:ℝ)*count h l) := by
  let w := charge x rows
  let t := 2*v-1
  let d := w (.inl 0)/(h:ℝ)-t
  have cert (c : Option (ColLabel h l)) :
      t ≤ mean x (fun i => (signed true (rows i) c : ℝ)) := by
    obtain ⟨j, hj⟩ := cover c
    have hv := valid j
    change v ≤ mean x (fun i => (pay true (rows i) (cols j):ℝ)) at hv
    rw [hj,signed_mean] at hv
    dsimp [t]; linarith
  have dpos : 0 ≤ d := by
    have hv := cert none
    change t ≤ mean x (fun i => (base (rows i):ℝ)) at hv
    rw [expected_base] at hv
    exact sub_nonneg.mpr hv
  have edge (p : Fin h) (c : Option (Fin l)) :
      w (.inl p.castSucc)-d ≤ w (match c with
          | none => .inl p.succ | some j => .inr (p,j)) := by
    have hc := cert (some (p,c))
    rw [expected_step] at hc
    change w (.inl p.castSucc)-(w (.inl 0)/(h:ℝ)-t) ≤ _
    dsimp only [w] at *
    linarith
  have gateWeight (p : Fin (h+1)) :
      w (.inl 0) - (p.val:ℝ)*d ≤ w (.inl p) := by
    induction p using Fin.induction with
    | zero => simp
    | succ p ih =>
      have step := edge p none
      change w (.inl p.castSucc)-d ≤ w (.inl p.succ) at step
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc] at *
      linarith
  have top : w (.inl 0)-(h:ℝ)*d = (h:ℝ)*t := by
    dsimp [d]; field_simp; ring
  have rowBound (a : RowLabel h l) : (h:ℝ)*t ≤ w a := by
    rw [←top]
    cases a with
    | inl p =>
      have hv : (p.val:ℝ) ≤ h := by exact_mod_cast (Nat.le_of_lt_succ p.isLt)
      linarith [gateWeight p, mul_le_mul_of_nonneg_right hv dpos]
    | inr pa =>
      obtain ⟨p,a⟩ := pa
      have hs := edge p (some a)
      change w (.inl p.castSucc)-d ≤ w (.inr (p,a)) at hs
      have hv : (p.val:ℝ)+1 ≤ h := by exact_mod_cast p.isLt
      have gp := gateWeight p.castSucc
      simp only [Fin.val_castSucc] at gp
      linarith [mul_le_mul_of_nonneg_right hv dpos]
  have sumAll := sum_le_sum (s:=univ) (fun a _ => rowBound a)
  have card : Fintype.card (RowLabel h l) = count h l := by simp [RowLabel,count]
  simp only [sum_const,card_univ,card,nsmul_eq_mul] at sumAll
  have bound := sumAll.trans (total_charge x rows)
  have hp : 0 < (h:ℝ) := by positivity
  have cp : 0 < (count h l:ℝ) := by unfold count; positivity
  have tt : t ≤ 1/((h:ℝ)*count h l) := by
    apply (le_div_iff₀ (mul_pos hp cp)).2
    nlinarith only [bound]
  dsimp only [t] at tt
  have eq : 1/((h:ℝ)*count h l) = 2*(1/(2*(h:ℝ)*count h l)) := by field_simp
  linarith


private theorem column_cover {h l m : ℕ} (hh : 0<h) (hm : 2 ≤ m)
    (dig : Fin h → Word l m) : Function.Surjective (FrontGame.colTag dig) := by
  let p0 : Fin h := ⟨0,hh⟩
  intro c
  rcases c with _ | ⟨p,(_|j)⟩
  · refine ⟨spareCol (h:=h) (dig p0), ?_⟩
    simp [FrontGame.colTag,colBlock,FrontWord.tag]
  · exact ⟨colIndex p (dig p),FrontGame.terminal_representative dig p⟩
  · let z : Fin m := ⟨0, by omega⟩
    let o : Fin m := ⟨1, by omega⟩
    let d := dig p j.succ
    let alt := if d=z then o else z
    have diff : alt ≠ d := by
      have zo : o ≠ z := by intro he; have := congrArg Fin.val he; contradiction
      dsimp [alt]
      split <;> grind
    let word (i : Fin (l+1)) := if i=j.succ then alt else dig p i
    refine ⟨colIndex p word, (FrontWord.tag_shell_iff _ _ _ _ _).2 ⟨by simp, ?_⟩⟩
    rw [wordAt_colIndex]
    refine ⟨?_,?_⟩
    · intro i hi
      have hne : i ≠ j.succ := by intro eq; subst i; simp at hi
      simp [word,hne]
    · simpa [word] using diff

theorem values {h l m : ℕ} (hh : 0<h) (hm : 2 ≤ m)
    (xr : RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    gameValue (fun i j => (FrontGame.board false xr dig i j:ℝ)) = 1/2 ∧
      gameValue (fun i j => (FrontGame.board true xr dig i j:ℝ)) =
         1/2 + 1/(2*(h:ℝ)*count h l) := by
  classical
  let A (b : Bool) i j := (FrontGame.board b xr dig i j:ℝ)
  let r : RowLabel h l := .inl 0
  have mt : 1 < m^(l+1) := one_lt_pow₀ (by omega) (by omega)
  let z : Fin (m^(l+1)) := ⟨0,by omega⟩
  let o : Fin (m^(l+1)) := ⟨1,by omega⟩
  let alt := if xr r = z then o else z
  have ne : xr r ≠ alt := by
    have zo : o ≠ z := by intro he; have := congrArg Fin.val he; contradiction
    dsimp [alt]
    split <;> grind
  let i0 := rowIndex r alt
  have inactive : FrontGame.rowTag xr i0 = none := by simp [i0,FrontGame.rowTag,ne]
  let x : Mix (Fin (dimension h l m)) := ⟨Pi.single i0 1,single_mem_stdSimplex ℝ i0⟩
  have pay_none (b : Bool) (c : Option (ColLabel h l)) :
      (pay b none c:ℝ) = 1/2 := by
    cases c with
    | none => simp [pay,signed,base,hit]
    | some c =>
      rcases c with ⟨p,(_|j)⟩ <;> simp [pay,signed,base,gate,hit]
  have safe (b : Bool) : lower (A b) x (1/2) := by
    intro j
    simp only [x,mean,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp [A,FrontGame.board,inactive,pay_none]
  have hi (b : Bool) : upper (A b) x 1 := by
    intro i
    simpa using mean_mono x (fun j => (show A b i j ≤ 1 by
      dsimp only [A]
      exact_mod_cast (FrontGame.unit hh b xr dig i j).2))
  have low := (bounds_value (safe false) (hi false)).1
  have bound : gameValue (A true) ≤ 1/2+1/(2*(h:ℝ)*count h l) := by
    unfold gameValue
    apply csSup_le (show (Set.Nonempty {v : ℝ | ∃ y, lower (A true) y v}) from ⟨1/2,x,safe true⟩)
    rintro v ⟨y,hy⟩
    exact strong_cap hh (FrontGame.rowTag xr) (FrontGame.colTag dig) (column_cover hh hm dig) y v hy
  have sep := FrontGame.separation hh xr dig
  change gameValue (A false) + _ ≤ gameValue (A true) at sep
  change gameValue (A false) = _ ∧ gameValue (A true) = _
  constructor <;> linarith

/-- The cyclic encoding used in the manuscript preserves these exact values. -/
theorem binary_values {h l m : ℕ} [NeZero (2*h)] (hh : 0<h) (hm : 2 ≤ m)
    (xr : RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    let val := fun b => gameValue (FrontBitPay.arr
        (FrontBitBlocks.matrix (2*h) (FrontGame.board b xr dig)))
    val false = 1/2 ∧ val true = 1/2 + 1/(2*(h:ℝ)*count h l) := by
  let reg (b : Bool) := FrontBitBlocks.regular (d:=2*h) (FrontGame.board b xr dig)
    (fun i j => FrontBitBlocks.grid hh b _ _)
  dsimp only
  rw [FrontBitPay.value_eq (reg false),FrontBitPay.value_eq (reg true)]
  exact values hh hm xr dig

#print axioms values
#print axioms binary_values
end
end Paper01.TightFamilyValue

