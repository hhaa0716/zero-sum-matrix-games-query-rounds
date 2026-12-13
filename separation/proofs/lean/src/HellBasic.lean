import BaseT

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b c H : ℝ} {i : Fin n} {v : Row n} {k : Cell n}
variable {D : Node n} {t : DT n}

theorem hellReadsBound (i : Fin n) (S : Finset (Cell n)) :
    0 ≤ reads i S ∧ reads i S ≤ n := by
  have hs : S.filter (fun c => c.1=i) ⊆ univ.image (fun j : Fin n => (i,j)) := by
    intro c hc
    obtain ⟨_,e⟩ := mem_filter.mp hc
    exact mem_image.mpr ⟨c.2,mem_univ _,by rw [←e]⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_univ,Fintype.card_fin] at h
  unfold reads
  exact ⟨by positivity, by exact_mod_cast h⟩

theorem hellObs (ok : Ok S q t) (hk : k ∈ S) (A : Board n) (b : Bool) :
    observed S t (Function.update A k b) = observed S t A := by
  induction ok with
  | done => rfl
  | @read S q j l r h _ _ ih ik =>
    have ne : j ≠ k := by rintro rfl; contradiction
    rw [observed,observed,Function.update_of_ne ne,ih (mem_insert_of_mem hk),ik (mem_insert_of_mem hk)]

theorem hellChild {l t : DT n} {w : Row n}
    (hl : Ok (insert k S) q l) (ht : Ok (insert k S) q t)
    (cap : ∀ A, charge w (observed S (.read k l t) A) ≤ H) :
    (∀ A, charge w (observed (insert k S) l A) ≤ H) ∧
    (∀ A, charge w (observed (insert k S) t A) ≤ H) := by
  constructor
  · intro A
    have h := cap (Function.update A k true)
    rw [observed,Function.update_self,if_pos rfl,hellObs hl (mem_insert_self ..)] at h
    exact h
  · intro A
    have h := cap (Function.update A k false)
    rw [observed,Function.update_self,if_neg (by decide),hellObs ht (mem_insert_self ..)] at h
    exact h

def hellTree (i : Fin n) (S : Finset (Cell n)) : DT n → DT n
  | .done _ => .done (reads i S / n)
  | .read k l t => .read k (hellTree i (insert k S) l) (hellTree i (insert k S) t)

theorem hellTreeOK (ok : Ok S q t) (i : Fin n) :
    Ok S q (hellTree i S t) := by
  induction ok with
  | @done S q v h =>
    rw [hellTree]
    obtain ⟨nn,le⟩ := hellReadsBound i S
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact .done (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hn).mpr le)
  | read hc hl ht il it => rw [hellTree]; exact .read hc il it

theorem hellEval (i : Fin n) (S : Finset (Cell n)) (t : DT n) (A : Board n) :
    (n:ℝ) * eval (hellTree i S t) A = reads i (observed S t A) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  induction t generalizing S with
  | done => rw [hellTree,eval,observed,mul_div_cancel₀ _ hn.ne']
  | read c l t hl ht =>
    rw [hellTree,eval,observed]
    split
    · apply hl
    · apply ht

theorem hellPay (i : Fin n) (θ : ℝ) (v : Row n) (t : DT n) :
    pay θ v (fun A => reads i (observed ∅ t A)) =
      (n:ℝ) * pay θ v (eval (hellTree i ∅ t)) := by
  unfold pay
  rw [← Law.smul]
  congr 1
  funext a
  rw [←Law.smul]
  congr 1
  funext A
  exact (hellEval i ∅ t A).symm

theorem hellMass (R : D.Ready i S) (K : Scale θ r) (hx : |x| ≤ r)
    (hk : k ∉ S) (v : Row n) :
    (D.push θ i v k 1).mass θ x + (D.push θ i v k (-1)).mass θ x = D.mass θ x := by
  have h := (R.pos K hx k.2).1
  rw [(R.jump hk θ x v 1).massEq h,(R.jump hk θ x v (-1)).massEq h]
  unfold prob; ring

def hellBank (S : Finset (Cell n)) (D : Node n) (i : Fin n) (v : Row n) (θ r x H : ℝ) :=
  D.mass θ x * (32 * total θ (D.w θ x) + 512 * θ * (H - charge (Function.update v i x) S)
      + 32 * r^2 * n * θ^2)

theorem hellBankLeaf (R : D.Ready i S) (K : Scale θ r) (hx : |x| ≤ r)
    (cap : charge (Function.update v i x) S ≤ H) :
    D.mass θ x * (∑ j, (D.slope0 θ j)^2) ≤ hellBank S D i v θ r x H := by
  apply mul_le_mul_of_nonneg_left _ (R.mass K hx)
  have h := sum_le_sum (s:=univ) (fun j _ => R.square K hx j)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold total
  linarith only [h,mul_nonneg K.pos.le (sub_nonneg.mpr cap)]

theorem hellBase (v : Row n) (i : Fin n) (θ x r H : ℝ) :
    hellBank ∅ (origin n) i v θ r x H = 512 * θ * H + 32 * r^2 * n * θ^2 := by
  have e (j : Fin n) : (origin n).term θ x j = 1 := by
    simp [Node.term,origin,Node.y,Node.z]
  have w : (origin n).w θ x = fun _ => θ := by
    funext j
    rw [Node.w,e]
    simp [Node.y,origin]
  unfold hellBank Node.mass
  simp only [e,prod_const_one,mul_one,w,Posterior.initial]
  simp [charge,origin]

end
end Matched.Center
