import V2Tree
namespace Matched
open Finset Posterior.Records
open scoped Classical
noncomputable section
variable {n : ℕ}
structure Leaf (n : ℕ) where
  tag : ℕ
  d : ℝ
  y : Row n
  u : Row n
  reward : ℝ

def partialPay (a : Marks n) (x : ℝ) (d : ℝ) (Y U : Row n) :=
  likelihood a d (replaceRow Y U x)

def Represents (t : DT n) (i : Fin n) (v : Row n) (r : ℝ) (N h : ℕ) (d : ℝ)
    (Y U : Row n) (T : Finset (Leaf n)) : Prop :=
  (∀ z ∈ T, h ≤ z.tag ∧ |z.reward| ≤ 1) ∧
  Policy Leaf.d Leaf.y Leaf.u r N d Y U T ∧
  ∀ (x : ℝ), |x| ≤ r → ∀ a : Marks n,
    ∑ z ∈ T, partialPay a x z.d z.y z.u * z.reward =
      partialPay a x d Y U * (bits (Function.update v i x) a).E (eval t)

set_option maxHeartbeats 1000000 in
theorem compile {S : Finset (Cell n)} {N : ℕ} {t : DT n} (ok : Ok S N t)
    (i : Fin n) (v : Row n) {r : ℝ} (hr : r ≤ 1) (hv : ∀ j, |v j| ≤ r)
    (h : ℕ) (d : ℝ) (Y U : Row n) (hu : ∀ j, (i,j) ∉ S → U j = 0) :
    ∃ T, Represents t i v r N h d Y U T := by
  induction ok generalizing h d Y U with
  | @done S q val bound =>
    let a : Leaf n := ⟨h,d,Y,U,val⟩
    refine ⟨{a},?_,Policy.leaf (D:=Leaf.d) (Y:=Leaf.y) (U:=Leaf.u) (a:=a),?_⟩
    · simp [a,bound]
    · intro x _ A
      simp [a,eval,Law.const]
  | @read S q c yes no fresh hl hm il im =>
    obtain ⟨k,j⟩ := c
    have freshvals (x : ℝ) (hx : |x| ≤ r) :
        |Function.update v i x k| ≤ 1 := by
      by_cases e : k = i
      · subst k; simpa using hx.trans hr
      · simpa [e] using (hv k).trans hr
    have combine (Y₁ U₁ Y₂ U₂ : Row n)
        (hl₀ : ∀ j', (i,j') ∉ insert (k,j) S → U₁ j' = 0)
        (hr₀ : ∀ j', (i,j') ∉ insert (k,j) S → U₂ j' = 0)
        (pol : ∀ A B, Disjoint A B →
          Policy Leaf.d Leaf.y Leaf.u r q (d/2) Y₁ U₁ A →
          Policy Leaf.d Leaf.y Leaf.u r q (d/2) Y₂ U₂ B →
          Policy Leaf.d Leaf.y Leaf.u r (q+1) d Y U (A ∪ B))
        (lt : ∀ x, replaceRow Y₁ U₁ x =
          move (replaceRow Y U x) j (Function.update v i x k))
        (rt : ∀ x, replaceRow Y₂ U₂ x =
          move (replaceRow Y U x) j (-Function.update v i x k)) :
        ∃ T, Represents (.read (k,j) yes no) i v r (q+1) h d Y U T := by
      obtain ⟨A,a,p,l⟩ := il h (d/2) Y₁ U₁ hl₀
      obtain ⟨B,b,p',m⟩ := im (h+A.sup Leaf.tag+1) (d/2) Y₂ U₂ hr₀
      have dis : Disjoint A B := by
        apply disjoint_left.mpr
        intro z ha hb
        have bb := (b z hb).1
        have aa : z.tag ≤ A.sup Leaf.tag := le_sup ha
        omega
      refine ⟨A ∪ B,?_,pol A B dis p p',?_⟩
      · intro z hz
        rcases mem_union.mp hz with ha|hb
        · exact a z ha
        · exact ⟨by have := (b z hb).1; omega,(b z hb).2⟩
      · intro x hx M
        rw [sum_union dis,l x hx M,m x hx M,branch M hl hm (freshvals x hx)]
        unfold partialPay
        rw [lt,rt,stepLikelihood,stepLikelihood]
        unfold probBit
        dsimp only
        cases M j <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring
    by_cases hk : k = i
    · subst k
      have hj := hu j fresh
      have next (u : ℝ) (a : Fin n) (ha : (i,a) ∉ insert (i,j) S) :
          Function.update U j u a = 0 := by
        have e : a ≠ j := by rintro rfl; simp at ha
        rw [Function.update_of_ne e]
        exact hu _ (fun h => ha (mem_insert_of_mem h))
      apply combine Y (Function.update U j 1) Y (Function.update U j (-1)) (next _) (next _)
      · exact fun _ _ dis l m => .target hj dis l m
      · intro x; rw [targetMove _ _ _ _ _ hj,mul_one,Function.update_self]
      · intro x; rw [targetMove _ _ _ _ _ hj,mul_neg_one,Function.update_self]
    · have prev (a : Fin n) (ha : (i,a) ∉ insert (k,j) S) := hu a (fun e => ha (mem_insert_of_mem e))
      apply combine (move Y j (v k)) U (move Y j (-v k)) U prev prev
      · exact fun _ _ dis l m => .other (hv k) dis l m
      · intro x; rw [otherMove,Function.update_of_ne hk]
      · intro x; rw [otherMove,Function.update_of_ne hk]

theorem full {N : ℕ} {t : DT n} (ok : Ok ∅ N t)
    (i : Fin n) (v : Row n) {r θ : ℝ} (hr : r ≤ 1) (hv : ∀ j, |v j| ≤ r)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ T : Finset (Leaf n), (∀ z ∈ T, |z.reward| ≤ 1) ∧
      Experiment Leaf.d Leaf.y Leaf.u r N T ∧
      ∀ x, |x| ≤ r → pay θ (Function.update v i x) (eval t) =
        ∑ z ∈ T, prob Leaf.d Leaf.y Leaf.u θ x z * z.reward := by
  obtain ⟨T,l,p,a⟩ := compile ok i v hr hv 0 1 (fun _ => 1) (fun _ => 0) (by simp)
  refine ⟨T,fun z hz => (l z hz).2,p,?_⟩
  intro x hx
  have he (A : Marks n) : partialPay A x 1 (fun _ => 1) (fun _ => 0) = 1 := by
    simp [partialPay,likelihood,replaceRow]
  have eq (A : Marks n) := (a x hx A).trans (by rw [he,one_mul])
  rw [pay,Law.E]
  simp only [← eq,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold prob markMixture
  rw [sum_mul]
  apply sum_congr rfl
  intro A _
  simp only [marks,Law.joint,coin,max_eq_right hθ,min_eq_right hθ1,partialPay,likelihood]
  ring

#print axioms compile
#print axioms full
end
end Matched

