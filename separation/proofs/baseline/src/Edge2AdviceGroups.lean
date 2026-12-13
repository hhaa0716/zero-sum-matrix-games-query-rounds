import Edge2AdviceGeometry
import Edge2SmoothLaw

/-! Each group is a disjoint subarray. Smooth tilting is performed within
each group. A union bound suffices, so no claim of independence between the
different groups is needed. -/
namespace Edge2.Advice
open Finset
open Real (exp)
noncomputable section
variable {m N l r k : ℕ} {s p : ℝ} {H : Row m}

def block (f : Fin l → Fin N) (B : Board m N) : Board m l := fun i j => B i (f j)
theorem blockMean (hs : 0 < s) (hs' : s ≤ 1/32) {f : Fin l → Fin N}
    (hf : Function.Injective f) (g : Row m → ℝ) :
    E (given N s H) (fun B => product (fun _ => g) (columns (block f B))) =
      E (given l s H) (fun B => product (fun _ => g) (columns B)) := by
  let S := univ.image f
  let F (i : Fin N) (x : Row m) := if i ∈ S then g x else 1
  have eq (B : Board m N) :
      product (fun _ => g) (columns (block f B)) = product F (columns B) := by
    unfold product F
    rw [← prod_filter,show univ.filter (fun i => i ∈ S) = S by ext;simp]
    exact (prod_image (f:=fun j => g (columns B j)) hf.injOn).symm
  have ew (i : Fin N) : E (colP s H) (F i) =
      if i ∈ S then E (colP s H) g else 1 := by
    by_cases e : i ∈ S
    · simp [F,e]
    simp only [F,e,if_false]
    exact (colDist hs hs' H).const 1
  rw [E_congr _ eq,columnsLaw,columnsLaw]
  simp only [ew]
  rw [← prod_filter,show univ.filter (fun i => i ∈ S) = S by ext;simp]
  simp [S,card_image_of_injective _ hf]

theorem blockBad (hs : 0 < s) (hs' : s ≤ 1/32) (hl : 0 < l)
    (hk : (hits H).card ≤ k) {f : Fin l → Fin N} (hf : Function.Injective f) :
    E (given N s H) (fun B => flag (failed s (block f B))) ≤
      2 * (m:ℝ) * exp (-(l:ℝ)*s^2/(16*drift s^k)) := by
  have h := (givenDist hs hs' H N).mono (fun B => dominates hl hs hs' H k (block f B))
  rw [E_sum _ univ (fun (i : Fin m) (B : Board m N) =>
    certificate s 1 k H i (block f B) + certificate s (-1) k H i (block f B))] at h
  apply h.trans
  have eb (i : Fin m) (a : ℝ) :
      E (given N s H) (fun B => certificate s a k H i (block f B)) =
      E (given l s H) (certificate s a k H i) := blockMean hs hs' hf _
  have eh (i : Fin m) := add_le_add (certMean hs hs' hk (Or.inl rfl) i l)
    (certMean hs hs' hk (Or.inr rfl) i l)
  simp only [E_add,eb]
  apply le_trans (sum_le_sum (fun i _ => eh i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [NeZero r] [NeZero l]
def label (f : Fin r × Fin l → Fin N) (j : Fin N) := (Function.invFun f j).1
def mask (f : Fin r × Fin l → Fin N) (g : Fin r) (j : Fin N) :=
  decide (label f j = g)
theorem maskLe (f : Fin r × Fin l → Fin N) (h : 1 ≤ 3*s*r) :
    Limited (mask f) s := by
  intro j
  have e (g : Fin r) : bit (mask f g j) = flag (label f j = g) := by simp [mask,bit,flag]
  simp only [e,uniqueFlag']
  exact h
def BadGroup (f : Fin r × Fin l → Fin N) (s : ℝ) (B : Board m N) :=
  ∃ g : Fin r, failed s (block (fun j => f (g,j)) B)
theorem witness {f : Fin r × Fin l → Fin N} (hf : Function.Injective f)
    (h : 2*s*r ≤ 1) {B : Board m N} (ok : ¬BadGroup f s B) : Feasible (mask f) s B := by
  have hr := avgDist (NeZero.pos r)
  have exists' (g : Fin r) :
      ∃ y : Vec l, Dist y ∧ ∀ i, |pay y (block (fun j => f (g,j)) B i)-1/2| ≤ s :=
    not_not.mp (not_exists.mp ok g)
  choose y good payy using exists'
  let z (a : Fin r × Fin l) := avg r a.1 * y a.1 a.2
  have sum (G : Fin N → ℝ) :
      E (send f z) G = E (avg r) (fun i => E (y i) (fun j => G (f (i,j)))) := by
    rw [sendE]
    unfold E z
    rw [Fintype.sum_prod_type]
    simp only [mul_sum,mul_assoc]
  have dz : Dist z := by
    refine ⟨fun u => mul_nonneg (hr.1 _) ((good _).1 _),?_⟩
    rw [Fintype.sum_prod_type]
    simp only [z,← mul_sum,fun i => (good i).2,mul_one,hr.2]
  refine ⟨send f z,sendDist _ dz,?_,?_⟩
  · intro i
    change |E (send f z) (fun j => bit (B i j)) - 1/2| ≤ s
    rw [sum]
    let F (g : Fin r) := pay (y g) (block (fun j => f (g,j)) B i)
    have l := hr.mono (f:=fun _ => 1/2-s) (g:=F)
      (fun g => by unfold F;linarith [(abs_le.mp (payy g i)).1])
    have u := hr.mono (f:=F) (g:=fun _ => 1/2+s)
      (fun g => by unfold F;linarith [(abs_le.mp (payy g i)).2])
    rw [hr.const] at l u
    change |E (avg r) F-1/2| ≤ s
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro g
    have e (i : Fin r) (j : Fin l) : bit (mask f g (f (i,j))) = flag (i=g) := by
      have ep : label f (f (i,j)) = i := congrArg Prod.fst (Function.leftInverse_invFun hf (i,j))
      unfold bit mask
      rw [ep]
      by_cases eq : i = g <;> simp [flag,eq]
    unfold omitMass
    rw [sum]
    simp only [e,fun i => (good i).const]
    simp only [avg,E,← mul_sum,uniqueFlag,mul_one]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos r))).mpr h
#print axioms blockBad
#print axioms witness
end
end Edge2.Advice