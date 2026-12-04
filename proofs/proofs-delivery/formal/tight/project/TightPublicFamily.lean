import TightSmallOracle
import TightPrefixCost
import TightFamilyValue
import TightFamilyLargeRun

/-! A deterministic promise-family solver. Only the public dimensions, radix,
block labels and replica/padding convention are supplied to the solver. Its
query rule and decoder are fixed before the bit and the two secret maps. -/
namespace Paper01.TightPublicFamily
open Adaptive FrontEncoding PathCollision ValueQueryModel TightFamilyLargeRun
noncomputable section
open scoped Classical

variable {h l m N : ℕ} [NeZero (2*h)] [NeZero (dimension h l m*(2*h))]
  [NeZero N]

abbrev denom (h l : ℕ) : ℝ := 2*(h:ℝ)*(FrontPay.count h l : ℝ)
def valueAt (h l : ℕ) (bit : Bool) : ℝ :=
  if bit then 1/2+1/denom h l else 1/2


private theorem output_good (hh : 0<h) (hm : 2 ≤ m)
    (fit : dimension h l m*(2*h) ≤ N) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m)
    (v e : ℝ) (goal : |v-valueAt h l b| ≤ e) :
    NearModel.Good (host fit b xr dig) e .value v := by
  let B := FrontBitBlocks.matrix (2*h) (FrontGame.board b xr dig)
  apply (PairPadGame.good_iff fit B e .value v).mpr
  change |v - Upper.IntervalSolver.gameValue (FrontBitPay.arr B)| ≤ e
  have hv := TightFamilyValue.binary_values hh hm xr dig
  cases b with
  | false =>
    replace hv := hv.1
    simpa only [B,hv,valueAt, Bool.false_eq_true, ↓reduceIte] using goal
  | true =>
    replace hv := hv.2
    simpa only [B,hv,valueAt, ↓reduceIte,denom] using goal

private theorem amount (h l : ℕ) : FrontPay.count h l = h*(l+1)+1 := by
  simp [FrontPay.count,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]


omit [NeZero N] in
private theorem exact_bit (hh : 0<h) (hm : 2 ≤ m)
    (fit : dimension h l m*(2*h) ≤ N) (x : ℝ) (hx : x=Real.log N)
    (px : 0<x) (hy : 1≤Real.log x) (gap : denom h l < x) :
    ∃ (R : ℕ) (ask : Rule (Cell N) ℚ) (report : Transcript (Cell N) ℚ → Bool),
      (R:ℝ) ≤ 5*x/Real.sqrt (Real.log x) ∧
      ∀ (b : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m),
        let tr := run ask (fun _ q => host fit b xr dig q.1 q.2) R
        report tr = b ∧ (queryCount tr : ℝ) ≤ 4*N*x^3 := by
  let : NeZero m := ⟨by omega⟩
  have fit' : 2*h*(h*(l+1)+1)*m^(l+1) ≤ N := by
    simpa only [dimension, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using fit
  by_cases cheap : (m:ℝ) ≤ x^2
  · let k := TightPrefixCost.block x m
    let R := TightPrefixCost.stages k (l+1)
    have hk := (TightPrefixCost.small hx px hy hh hm fit' cheap).1
    have enough : l+1 ≤ R*k := TightPrefixCost.stages_spec hk
    obtain ⟨rbound, lbound⟩ := TightPrefixCost.small_terminal hx px hy hh hm fit' cheap
    let e (i : Fin (dimension h l m*(2*h))) := i.castLE fit
    let p : Fin h := ⟨h-1,by omega⟩
    have last : p.val+1=h := by dsimp [p]; omega
    let b0 : Fin (2*h) := 0
    refine ⟨R+1,TightSmallOracle.rule e p b0 k R,TightSmallOracle.report e p b0 k R,?_,?_⟩
    · exact rbound.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    · intro b xr dig
      have proj (i : Fin (dimension h l m*(2*h))) : PairPadGame.project fit (e i) = i := by
        simp [e,PairPadGame.project,i.isLt]
      have reg : FrontBitPay.Regular (FrontGame.board b xr dig)
          (fun i j => host fit b xr dig (e i) (e j)) := by
        simp only [host,PairPadGame.pad,proj]
        exact FrontBitBlocks.regular _ (fun _ _ => FrontBitBlocks.grid hh b _ _)
      obtain ⟨ans,pay⟩ := TightSmallOracle.correct (by omega) e p last b0 k R enough
        b xr dig _ reg
      refine ⟨ans,?_⟩

      rw [pay]
      have sizeBound : (TightNativeProbe.Size h l m (2*h):ℝ) ≤ N := by exact_mod_cast fit
      calc
        ((TightNativeProbe.Size h l m (2*h) * (R*m^k+1) : ℕ) : ℝ) =
            (TightNativeProbe.Size h l m (2*h):ℝ) * ((R*m^k+1 : ℕ):ℝ) := Nat.cast_mul _ _
        _ ≤ (N:ℝ)*(4*x^3) := mul_le_mul sizeBound lbound (by positivity) (by positivity)
        _ = 4*(N:ℝ)*x^3 := by ring
  · have gap' : 2*(h:ℝ)*((h:ℝ)*(l+1)+1) < x := by
      simpa only [denom,amount,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using gap
    obtain ⟨rbound,lbound⟩ := TightPrefixCost.large_certificate hx px hy hh
      (by omega : 0<l+1) hm fit' (lt_of_not_ge cheap) (by simpa using gap')
    refine ⟨rounds h l,queryRule fit,output fit,?_,?_⟩
    · simpa only [rounds,amount] using rbound
    · intro b xr dig
      obtain ⟨ans,pc⟩ := TightFamilyLargeRun.correct hh fit b xr dig
      refine ⟨ans,?_⟩

      have H : (rounds h l:ℝ)*(h+1) ≤ 3*x := by
        simpa [rounds,amount] using lbound
      have x1 : 1≤x := by linarith [Real.log_le_sub_one_of_pos px]
      have cube : x ≤ x^3 := by simpa using pow_le_pow_right₀ x1 (by decide : 1≤3)
      have paidR : (queryCount (run (queryRule fit) (fun _ p => host fit b xr dig p.1 p.2) (rounds h l)) : ℝ) ≤ (rounds h l : ℝ)*N*(h+1) := by exact_mod_cast pc
      calc
        _ ≤ _ := paidR
        _ = (N:ℝ)*((rounds h l:ℝ)*(h+1)) := by ring
        _ ≤ (N:ℝ)*(4*x^3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring

/-- Every publicly specified family admits a single rule for all its hidden
instances. Precision is the original absolute error 1/(2 log N). -/
theorem main (hh : 0<h) (hm : 2 ≤ m)
    (fit : dimension h l m*(2*h) ≤ N) (px : 0<Real.log N) (hy : 1≤Real.log (Real.log N)) :
    ∃ (R : ℕ) (ask : Rule (Cell N) ℚ) (report : Transcript (Cell N) ℚ → ℝ),
      (R:ℝ) ≤ 5*Real.log N/Real.sqrt (Real.log (Real.log N)) ∧
      ∀ (b : Bool) (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m),
        let A := host fit b xr dig
        let tr := run ask (fun _ q => A q.1 q.2) R
        NearModel.Good A (1/(2*Real.log N)) .value (report tr) ∧
          (queryCount tr : ℝ) ≤ 4*N*(Real.log N)^3 := by
  let x := Real.log (N:ℝ)
  by_cases gap : denom h l < x
  · obtain ⟨R,ask,out,rb,cert⟩ := exact_bit hh hm fit x rfl px hy gap
    refine ⟨R,ask,fun tr => valueAt h l (out tr),rb,?_⟩
    intro b xr dig
    obtain ⟨res,pc⟩ := cert b xr dig
    refine ⟨?_,pc⟩
    apply output_good hh hm fit
    dsimp only
    rw [res,sub_self,abs_zero]
    positivity
  · have den : x ≤ denom h l := le_of_not_gt gap
    have hgap := one_div_le_one_div_of_le px den
    have dp : 0<denom h l := lt_of_lt_of_le px den
    refine ⟨0,fun _ _ => [],fun _ => 1/2+(1/denom h l)/2,by simp; positivity,?_⟩
    intro b xr dig
    refine ⟨?_,by simp [run,queryCount]; positivity⟩
    apply output_good hh hm fit
    change |1/2+(1/denom h l)/2-valueAt h l b| ≤ 1/(2*x)
    rw [show 1/(2*x)=(1/x)/2 by ring]
    cases b <;> simp only [valueAt,Bool.false_eq_true,↓reduceIte]
    all_goals
      apply abs_le.mpr
      constructor <;> linarith [one_div_pos.mpr dp]

#print axioms main
end
end Paper01.TightPublicFamily





