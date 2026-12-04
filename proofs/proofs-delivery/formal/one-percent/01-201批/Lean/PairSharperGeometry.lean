import GuardGeometry
import PairShell
import PairSharperScale

/-! Bounds for the concrete 99-layer schedule with shrinkage N⁵. -/
namespace Paper01.PairSharperGeometry
open PairSharperScale
variable {N : ℕ}
set_option exponentiation.threshold 11000
set_option maxRecDepth 20000

theorem nested (h : 2≤N) : ∀ a b, a≤b → b≤99 → size N b ≤ size N a := by
  have step := (geometry h).2.2.2.1
  have powpos : 0<N^5 := Nat.pow_pos (by omega)
  intro a b ab hb
  induction b with
  | zero => have := Nat.eq_zero_of_le_zero ab; subst a; rfl
  | succ b ih =>
    by_cases eq : a=b+1
    · subst a; rfl
    · have weaker : size N (b+1) ≤ size N (b+1)*N^5 := by
        simpa using Nat.mul_le_mul_left (size N (b+1)) powpos
      exact (weaker.trans (step b (by omega))).trans (ih (by omega) (by omega))

theorem core_lt (h : 2≤N) : size N 0 < dimension N := by
  change N^4945 < N^4950
  exact Nat.pow_lt_pow_right h (by decide)

theorem shape (h : 2≤N) : Geo.Shape (dimension N) 99 (size N 0) (size N) := by
  obtain ⟨_,_,term,_,_,_,_,pos,_,fit⟩ := geometry h
  exact ⟨by decide,by omega,(core_lt h).le,term ▸ pos,
    by simpa only [PairShell.sizes_self] using nested h⟩

noncomputable def atom (N : ℕ) : ℝ := 1/((dimension N:ℝ)*(N:ℝ)^5)

private theorem ordinary {w v : ℕ} (hN : 2≤N) (hw : 0<w) (step : v*N^5 ≤ w) :
    (99:ℝ)/((dimension N-99:ℕ):ℝ)*(v:ℝ)/(w:ℝ) ≤ 198 * atom N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,fit⟩ := geometry hN
  have hn : (0:ℝ) < dimension N := by exact_mod_cast (by omega : 0<dimension N)
  have hn' : (198:ℝ) ≤ dimension N := by exact_mod_cast fit
  have hbase : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hstep : (v:ℝ)*(N:ℝ)^5 ≤ w := by exact_mod_cast step
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have diff : 0 < (dimension N:ℝ)-99 := by linarith
  rw [Nat.cast_sub (by omega : 99≤dimension N),Nat.cast_ofNat,atom]
  have bound : (99:ℝ)/((dimension N:ℝ)-99) ≤ 198/(dimension N:ℝ) := by
    apply (div_le_div_iff₀ diff hn).mpr
    linarith
  have shrink : (v:ℝ)/w ≤ 1/(N:ℝ)^5 := by
    apply (div_le_div_iff₀ hw' (by positivity)).mpr
    simpa using hstep
  calc
    _ = ((99:ℝ)/((dimension N:ℝ)-99))*((v:ℝ)/w) := by ring
    _ ≤ (198/(dimension N:ℝ))*(1/(N:ℝ)^5) :=
      mul_le_mul bound shrink (by positivity) (by positivity)
    _ = _ := by ring

theorem first (hN : 2≤N) :
    99*(size N 0:ℝ)/((dimension N:ℝ)*dimension N) ≤ 198*atom N := by
  have hr := (shape hN).hrn
  have sub : (99:ℝ)/(dimension N:ℝ) ≤ 99/((dimension N-99:ℕ):ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<dimension N-99 by omega))
      (by exact_mod_cast Nat.sub_le (dimension N) 99)
  have bound := ordinary hN (w:=dimension N) (by omega) (geometry hN).1.le
  refine le_trans ?_ bound
  calc
    _ = (99:ℝ)/(dimension N:ℝ)*(size N 0:ℝ)/dimension N := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right sub (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem ratios (hN : 2≤N) (a : ℕ) (ha : a<99) :
    (99:ℝ)/((dimension N-99:ℕ):ℝ)*(size N (a+1):ℝ)/(size N a:ℝ) ≤ 198*atom N := by
  have pos := (shape hN).positive
  exact ordinary hN (pos.trans_le (nested hN a 99 ha.le le_rfl)) ((geometry hN).2.2.2.1 a ha)

theorem combined (hN : 2≤N) :
    198 * atom N + (largeRows N:ℝ)/dimension N*(size N 99:ℝ)/(size N (99-1):ℝ) +
      (smallRows N:ℝ)/dimension N/(size N 99:ℝ) +
      (1/(colors N:ℝ))/(size N (99-1):ℝ) ≤ 201/((dimension N:ℝ)*(N:ℝ)^5) := by
  obtain ⟨rect,noise,final⟩ := tails hN
  have hrect : (largeRows N:ℝ)/dimension N*(terminal N:ℝ)/width N ≤ atom N := by
    apply le_trans _ rect
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  change 198 * atom N + (largeRows N:ℝ)/dimension N*(terminal N:ℝ)/width N +
    (smallRows N:ℝ)/dimension N/terminal N + (1/(colors N:ℝ))/width N ≤ _
  rw [div_div, div_div]
  unfold atom at hrect ⊢
  rw [show 201 / ((dimension N:ℝ)*(N:ℝ)^5) =
    201*(1/((dimension N:ℝ)*(N:ℝ)^5)) by ring]
  linarith only [hrect,final,noise]

#print axioms shape
#print axioms ratios
#print axioms combined
end Paper01.PairSharperGeometry
