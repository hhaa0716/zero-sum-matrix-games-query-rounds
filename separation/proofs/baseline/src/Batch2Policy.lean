import Batch2FPBrouwer
import Batch2Posterior

/-! Simultaneous posterior policies for any finite pair of continuation
trees. An index H encodes both the player and its public pre-step history.
Each node draws a label and a flag using two policy addresses in H.
Joint kernels are obtained by two successive nodes with the same history.
Terminal vectors encode the hindsight comparator for the given matrix. -/
namespace Batch2
open Finset Real
noncomputable section
variable {H I A : Type} [Fintype I]

def flag (p z : I → ℝ) (i : I) (d : Bool) : ℝ :=
  if d then delayed p z i else ordinary p z i

theorem flag_cont (i : I) (d : Bool) :
    Continuous (fun v : (I → ℝ) × (I → ℝ) => flag v.1 v.2 i d) := by
  cases d with
  | false => exact (continuous_flags i).1
  | true => exact (continuous_flags i).2

theorem flag_prob {p z : I → ℝ} (hp : Prob p) (hz : Prob z) :
    Prob (fun ix : I × Bool => flag p z ix.1 ix.2) := by
  constructor
  · rintro ⟨i,d⟩
    cases d with
    | false => exact (flags hp hz i).1
    | true => exact (flags hp hz i).2.1
  · rw [Fintype.sum_prod_type]
    convert hz.2 using 1
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    exact (add_comm _ _).trans (flags hp hz i).2.2

theorem mix_prob {D : Type} [Fintype D] {p : D → ℝ} {X : D → I → ℝ}
    (hp : Prob p) (hx : ∀ d, Prob (X d)) : Prob (fun i => ∑ d, p d * X d i) := by
  constructor
  · exact fun i => sum_nonneg fun d _ => mul_nonneg (hp.1 d) ((hx d).1 i)
  · rw [sum_comm]
    simp only [← mul_sum,fun d => (hx d).2,mul_one,hp.2]

inductive Plan (H I : Type) [Fintype I] where
  | leaf (X : I → ℝ) (valid : Prob X)
  | node (start cur : H) (kids : I × Bool → Plan H I)

def Plan.run (v : H → I → ℝ) : Plan H I → I → ℝ
  | .leaf X _ => X
  | .node a b ks => fun i =>
    ∑ ix : I × Bool, flag (v a) (v b) ix.1 ix.2 * (ks ix).run v i

theorem Plan.valid (P : Plan H I) {v : H → I → ℝ} (hp : ∀ h, Prob (v h)) :
    Prob (P.run v) := by
  induction P with
  | leaf _ ok => exact ok
  | node a b ks ih => exact mix_prob (flag_prob (hp a) (hp b)) ih

theorem Plan.cont (P : Plan H I) (i : I) : Continuous (fun v => P.run v i) := by
  induction P with
  | leaf => exact continuous_const
  | node a b ks ih =>
    simp only [run]
    apply continuous_finsetSum
    intro ix _
    have cv : Continuous (fun v : H → I → ℝ => (v a,v b)) := by fun_prop
    exact ((flag_cont ix.1 ix.2).comp cv).mul (ih ix)

variable [Fintype H] [Fintype A] [Nonempty I]

def table (H I : Type) [Fintype I] : Set (H → I → ℝ) :=
  Set.univ.pi fun _ => stdSimplex ℝ I

def response (P : H → A → Plan H I) (m : H → A → ℝ) (v : H → I → ℝ) :=
  fun h i => ∑ a, m h a * (P h a).run v i

/-- The table of simultaneous posterior means exists even with arbitrary
fallback distributions assigned at histories with no compatible matrix. -/
theorem fixed (P : H → A → Plan H I) (m : H → A → ℝ)
    (hm : ∀ h, Prob (m h)) :
    ∃ v : H → I → ℝ, (∀ h, Prob (v h)) ∧ response P m v = v := by
  have valid (v : table H I) : ∀ h, Prob (v.val h) :=
    fun h => v.property h (Set.mem_univ _)
  have maps (v : table H I) : response P m v.val ∈ table H I :=
    fun h _ => mix_prob (hm h) (fun a => (P h a).valid (valid v))
  have cont : Continuous (response P m) := by
    unfold response
    apply continuous_pi
    intro h
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro a _
    exact continuous_const.mul ((P h a).cont i)
  let f : C(table H I, table H I) :=
    ⟨fun v => ⟨response P m v.val,maps v⟩,
      (cont.comp continuous_subtype_val).subtype_mk maps⟩
  have cvx : Convex ℝ (table H I) := convex_pi (fun _ _ => convex_stdSimplex ℝ I)
  have cp : IsCompact (table H I) := isCompact_univ_pi (fun _ => isCompact_stdSimplex ℝ I)
  classical
  have ne : (table H I).Nonempty :=
    ⟨fun _ => Pi.single (Classical.arbitrary I) 1,
      fun _ _ => single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  obtain ⟨v,eq⟩ := Batch2FP.brouwer_fixed_point _ cvx cp ne f
  exact ⟨v.val,valid v,congrArg Subtype.val eq⟩

def restrict (p : A → ℝ) (C : A → Bool) (a : A) := if C a then p a else 0
def weight (p : A → ℝ) (C : A → Bool) := ∑ a, restrict p C a
def conditional (p : A → ℝ) (C : A → Bool) :=
  if weight p C = 0 then p else fun a => restrict p C a / weight p C

omit [Nonempty I] in
theorem conditional_spec {p : A → ℝ} (hp : Prob p) (C : A → Bool) :
    Prob (conditional p C) ∧
      ∀ a, weight p C * conditional p C a = restrict p C a := by
  have nn (a : A) : 0 ≤ restrict p C a := by
    unfold restrict
    split
    · exact hp.1 a
    · exact le_rfl
  have w0 : 0 ≤ weight p C := sum_nonneg fun a _ => nn a
  unfold conditional
  split
  · rename_i e
    refine ⟨hp,?_⟩
    intro a
    have l : restrict p C a ≤ weight p C :=
      single_le_sum (fun b _ => nn b) (mem_univ _)
    rw [e,zero_mul]
    exact le_antisymm (nn a) (l.trans e.le)
  · rename_i ne
    refine ⟨⟨fun a => div_nonneg (nn a) w0,?_⟩,fun a => mul_div_cancel₀ _ ne⟩
    rw [← Finset.sum_div]
    exact div_self ne

theorem posterior_table (P : H → A → Plan H I) {p : A → ℝ} (hp : Prob p)
    (C : H → A → Bool) :
    ∃ v : H → I → ℝ, (∀ h, Prob (v h)) ∧
    ∀ h i (c : ℝ),
      (∑ a, restrict p (C h) a * c * (P h a).run v i) =
        (∑ a, restrict p (C h) a * c * v h i) := by
  obtain ⟨v,hv,e⟩ := fixed P (fun h => conditional p (C h))
    (fun h => (conditional_spec hp _).1)
  refine ⟨v,hv,?_⟩
  intro h i c
  calc
    _ = (∑ a, restrict p (C h) a * (P h a).run v i) * c := by
      rw [sum_mul];exact sum_congr rfl fun _ _ => by ring
    _ = (weight p (C h) * response P (fun k => conditional p (C k)) v h i) * c := by
      unfold response
      rw [mul_sum]
      apply congrArg (· * c)
      apply sum_congr rfl
      intro a _
      rw [← mul_assoc,(conditional_spec hp _).2]
    _ = _ := by rw [e,← sum_mul,← sum_mul]; unfold weight;ring

#print axioms flag_prob
#print axioms Plan.cont
#print axioms fixed
#print axioms posterior_table
end
end Batch2

