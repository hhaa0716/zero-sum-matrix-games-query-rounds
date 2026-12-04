import GapMaskLocalValueMain

/-! Promised inputs with identical global value, the same free background,
and a separation in the local value on the actual sampled polytopes. -/
namespace Paper01.GapMaskGuard
open BinaryReduction.FrontTwoBatch FrontHistLocal
open Finset GapCutLocal GapMaskProbe Upper.DenseTransfer FrontBlind GapMaskLocalValueMain
open scoped Classical
noncomputable section
variable {n H : ℕ}

def guard (r : Fin n) (A : Board n) : Board n := fun c => if c.1 = r then 1 else A c
abbrev guardStrong (S : Set (Fin n)) (r i : Fin n) := guard r (GapMaskLocalValueBoard.strong S i)
abbrev guardWeak (S : Set (Fin n)) (r i j : Fin n) := guard r (GapMaskLocalValueBoard.weak S i j)

theorem guard_binary (r : Fin n) (A : Board n) (h : ∀ a, A a = 0 ∨ A a = 1)
    (a : Cell n) : guard r A a = 0 ∨ guard r A a = 1 := by
  by_cases e : a.1 = r <;> simp [guard,e,h]

theorem agree_off (S : Set (Fin n)) (r i j : Fin n) {c : Cell n} (hc : c ≠ (i,j)) :
    guardWeak S r i j c = guardStrong S r i c := by
  simp only [guardWeak,guardStrong,guard,GapMaskLocalValueBoard.agree_off S i j hc]

theorem public_strong (R S : Set (Fin n)) (r : Fin n) {i : Fin n} (hi : i ∈ R)
    (a : Cell n) (h : ¬(a.1 ∈ R ∧ a.2 ∉ S)) :
    guardStrong S r i a = guard r (GapMaskLocalValueBoard.background S) a := by
  simp only [guardStrong,guard,GapMaskLocalValueBoard.strong_public_off R S hi a h]

theorem public_weak (R S : Set (Fin n)) (r : Fin n) {i j : Fin n} (hi : i ∈ R) (hj : j ∉ S)
    (a : Cell n) (h : ¬(a.1 ∈ R ∧ a.2 ∉ S)) :
    guardWeak S r i j a = guard r (GapMaskLocalValueBoard.background S) a := by
  simp only [guardWeak,guard,GapMaskLocalValueBoard.weak_public_off R S hi hj a h]

private theorem global_guard (r : Fin n) (A : Board n) (h : ∀ a, A a = 0 ∨ A a = 1) :
    Upper.IntervalSolver.gameValue (mat (guard r A)) = 1 := by
  let x : Upper.IntervalSolver.Mix (Fin n) := ⟨atom r 1, fun k => by simp [atom]; positivity,
    by
      rw [Finset.sum_eq_single r]
      · simp [atom]
      · intro k _ hk
        simp [atom,hk]
      · simp⟩
  have lo : Upper.IntervalSolver.lower (mat (guard r A)) x 1 := by
    intro j
    simp [Upper.IntervalSolver.mean,x,atom,ite_mul,mat,guard]
  have up : Upper.IntervalSolver.upper (mat (guard r A)) x 1 := by
    intro i
    apply (Upper.IntervalSolver.mean_mono x (g:=fun _ => 1) _).trans (Upper.IntervalSolver.mean_const x 1).le
    intro j
    rcases guard_binary r A h (i,j) with eq|eq <;> simp [mat,eq]
  have hk := Upper.IntervalSolver.bounds_value lo up
  exact le_antisymm hk.2 hk.1

theorem global_strong (S : Set (Fin n)) (r i : Fin n) :
    Upper.IntervalSolver.gameValue (mat (guardStrong S r i)) = 1 :=
  global_guard r _ (GapMaskLocalValueBoard.strong_binary S i)

theorem global_weak (S : Set (Fin n)) (r i j : Fin n) :
    Upper.IntervalSolver.gameValue (mat (guardWeak S r i j)) = 1 :=
  global_guard r _ (GapMaskLocalValueBoard.weak_binary S i j)

private theorem atom_dot (i : Fin n) (a : ℝ) (f : Fin n → ℝ) :
    dot (atom i a) f = a*f i := by simp [dot,atom,ite_mul]

private theorem blend_dot (i j : Fin n) (a : ℝ) (f : Fin n → ℝ) :
    dot (blend i j a) f = (1-a)*f i+a*f j := by
  unfold blend
  rw [dot_add_weights,atom_dot,atom_dot]

theorem local_strong (L : Layout n H) (r : Fin n) {i : Fin n} (hi : i ∈ L.P 0) :
    value L (guardStrong (L.Q (Fin.last H)) r i) = 1 := by
  obtain ⟨j,hj⟩ := L.colNonempty
  let A := guardStrong (L.Q (Fin.last H)) r i
  let o := solve (mat A) L.P L.Q L.b L.monP L.monQ L.rowNonempty L.colNonempty
    (fun k => L.betaNonneg.trans (L.betaLeast k))
  have hb k := L.betaNonneg.trans (L.betaLeast k)
  have row := o.rowUpper _ (blend_mem L.monP hi i (t:=0) (by norm_num) (by norm_num) hb)
  have col := o.colLower _ (blend_mem L.monQ hj j (t:=0) (by norm_num) (by norm_num) hb)
  have hh := L.monQ (Fin.zero_le (Fin.last H)) hj
  have colone (k : Fin n) : mat A k j = 1 := by simp [A,mat,guardStrong,guard,GapMaskLocalValueBoard.strong,hh]
  have rowone (k : Fin n) : mat A i k = 1 := by simp [A,mat,guardStrong,guard,GapMaskLocalValueBoard.strong]
  simp only [pay,blend_dot,colone,sub_zero,one_mul,zero_mul,add_zero] at row col
  simp [dot,rowone,o.hy.1.2] at row
  simp [dot,o.hx.1.2] at col
  exact le_antisymm col row

private theorem mass {P : Fin (H+1) → Set (Fin n)} {b : Fin (H+1) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ poly P b) {j : Fin n} (hj : j ∉ P (Fin.last H)) :
    x j ≤ b (Fin.last H) := by
  apply le_trans _ (hx.2 (Fin.last H))
  apply single_le_sum (f:=x) (fun k _ => hx.1.1 k)
  simpa using hj

theorem local_weak (L : Layout n H) {r i j : Fin n} (hr : r ∉ L.P (Fin.last H))
    (hi : i ∈ L.P 0) (hj : j ∉ L.Q (Fin.last H)) :
    value L (guardWeak (L.Q (Fin.last H)) r i j) = 1-beta L+(beta L)^2 := by
  obtain ⟨j0,hj0⟩ := L.colNonempty
  let S := L.Q (Fin.last H)
  let A := guardWeak S r i j
  let β := beta L
  let o := solve (mat A) L.P L.Q L.b L.monP L.monQ L.rowNonempty L.colNonempty
    (fun k => L.betaNonneg.trans (L.betaLeast k))
  have rij : i ≠ r := fun eq => hr (eq ▸ L.monP (Fin.zero_le _) hi)
  have c0 : j0 ∈ S := L.monQ (Fin.zero_le _) hj0
  have jj : j0 ≠ j := fun eq => hj (eq ▸ c0)
  have h1 (k : Fin n) : mat A r k = 1 := by simp [A,mat,guardWeak,guard]
  have h2 (k : Fin n) : mat A i k = 1 - (if k = j then 1 else 0) := by
    by_cases h : k = j <;> simp [A,mat,guardWeak,guard,rij,GapMaskLocalValueBoard.weak,GapMaskLocalValueBoard.strong,h]
  have h3 (k : Fin n) : mat A k j0 = 1 := by
    simp [A,mat,guardWeak,guard,GapMaskLocalValueBoard.weak,GapMaskLocalValueBoard.strong,c0,jj]
  have h4 (k : Fin n) : mat A k j = if k = r then 1 else 0 := by
    by_cases z : k = r <;> by_cases v : k = i <;>
      simp [A,mat,guardWeak,guard,z,v,rij,GapMaskLocalValueBoard.weak,GapMaskLocalValueBoard.strong,S,hj]
  have hl := o.rowUpper _ (blend_mem L.monP hi r L.betaNonneg L.betaLeOne L.betaLeast)
  have hu := o.colLower _ (blend_mem L.monQ hj0 j L.betaNonneg L.betaLeOne L.betaLeast)
  have lhs : pay (mat A) (blend i r β) o.y = (1-β)*(1-o.y j)+β := by
    rw [pay,blend_dot]
    simp [dot,h1,h2,mul_sub,Finset.sum_sub_distrib,mul_ite,o.hy.1.2]
  have rhs : pay (mat A) o.x (blend j0 j β) = (1-β)+β*o.x r := by
    simp only [pay,blend_dot,h3,h4,mul_one]
    simp [dot,mul_add,Finset.sum_add_distrib,mul_ite,← Finset.sum_mul,o.hx.1.2]
    ring
  have rowmass : o.x r ≤ β := mass o.hx hr
  have colmass : o.y j ≤ β := mass o.hy hj
  have bn : 0 ≤ β := L.betaNonneg
  have bc : 0 ≤ 1-β := sub_nonneg.mpr L.betaLeOne
  apply le_antisymm
  · change o.w ≤ 1-β+β^2
    nlinarith only [hu.trans_eq rhs, mul_nonneg bn (sub_nonneg.mpr rowmass)]
  · change 1-β+β^2 ≤ o.w
    nlinarith only [lhs.symm.trans_le hl, mul_nonneg bc (sub_nonneg.mpr colmass)]

#print axioms local_strong
#print axioms local_weak
#print axioms global_strong
#print axioms global_weak
end
end Paper01.GapMaskGuard
