import S3History

/-! Untruncated causal scripts on the finite grid, with an explicit
certificate of both total cost and interval correctness. -/
namespace Thin
open Finset Batch2 BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section

structure Script (n J M : ℕ) where
  requests : Requests n J
  response : Grid n J → Answer n
  next : Thin.causal requests M
  last : ∀ a b, agree requests a b M → response a = response b

variable {n J M : ℕ} {Q ε : ℝ}

namespace Script
variable (c : Script n J M)

def hit (Q ε : ℝ) (a : Grid n J) : Prop :=
  (paid c.requests a M : ℝ) ≤ Q ∧ Batch2.valid ε (board a) (c.response a)
def bad (Q ε : ℝ) (a : Grid n J) : ℝ := if c.hit Q ε a then 0 else 1

end Script

theorem Protocol.bayes [NeZero n] {S V D : Type} (P : Protocol n S V D M Q ε)
    (hJ : 0 < J) {p : Grid n J → ℝ} (hp : Prob p) :
    ∃ c : Script n J M, E p (c.bad Q ε) ≤ 1/8 := by
  obtain ⟨q,x,step,v,ok,count,e⟩ := P.prefix hJ hp M le_rfl
  let c : Script n J M := ⟨q,fun a => P.out (P.visible (x a)),step,
    fun a b h => congrArg P.out (v a b h)⟩
  refine ⟨c,(E_mono hp ?_).trans e⟩
  intro a
  obtain ⟨nn,good⟩ := P.final J hJ a (x a) (ok a)
  unfold Script.bad
  split
  · exact nn
  · rename_i miss
    apply le_of_not_gt
    intro small
    obtain ⟨budget,output⟩ := good small
    rw [count a] at budget
    exact miss ⟨budget,output⟩

/-- Compress to the finite set of binary success profiles, retaining a
realizing script per profile. No bound on the state space is necessary. -/
abbrev Profile (n J M : ℕ) (Q ε : ℝ) :=
  {g : Grid n J → Bool // ∃ c : Script n J M, ∀ a, g a = decide (c.hit Q ε a)}

def realize (g : Profile n J M Q ε) := g.property.choose

set_option maxHeartbeats 500000 in
theorem Protocol.common [NeZero n] {S V D : Type} (P : Protocol n S V D M Q ε)
    (hJ : 0 < J) :
    ∃ q : Profile n J M Q ε → ℝ, Prob q ∧
      ∀ a, E q (fun g => (realize g).bad Q ε a) ≤ 1/8 := by
  let D := Profile n J M Q ε
  let encode := fun c : Script n J M =>
    (⟨fun a => decide (c.hit Q ε a),c,fun _ => rfl⟩ : D)
  have ex : Nonempty D := by
    let p : Grid n J → ℝ := Pi.single (Classical.arbitrary (Grid n J)) (1:ℝ)
    exact ⟨encode (P.bayes hJ (p:=p) (single_mem_stdSimplex ℝ _)).choose⟩
  apply remove_prior (fun a (g : D) => (realize g).bad Q ε a)
  intro p hp
  obtain ⟨c,e⟩ := P.bayes hJ hp
  let g := encode c
  refine ⟨_,single_mem_stdSimplex ℝ g,?_⟩
  have eq (a : Grid n J) : (realize g).hit Q ε a ↔ c.hit Q ε a := by
    have h := g.property.choose_spec a
    change decide (c.hit Q ε a) = decide ((realize g).hit Q ε a) at h
    exact decide_eq_decide.mp h.symm
  have atom (a : Grid n J) : E (Pi.single g (1:ℝ)) (fun u => (realize u).bad Q ε a) =
      c.bad Q ε a := by
    unfold E
    rw [sum_eq_single g]
    · simp only [Pi.single_eq_same,one_mul,Script.bad,eq a]
    · intro u _ ne;rw [Pi.single_eq_of_ne ne,zero_mul]
    · simp
  apply le_trans _ e
  apply E_mono hp
  intro a
  exact (atom a).le

#print axioms Protocol.bayes
#print axioms Protocol.common
end
end Thin
