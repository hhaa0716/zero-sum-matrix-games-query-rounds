import Batch2History
import Batch2Ordinary

namespace Batch2.Online
open Finset Real
open scoped Classical
noncomputable section
variable {Ω H I : Type} [Fintype Ω] [Fintype I] [Nonempty I]
variable {T : ℕ} {μ : Ω → ℝ} {F : ℕ → Ω → H} {P : ℕ → Ω → Ω → ℝ}
variable {X : Ω → I → ℝ} {w : Ω → ℝ} {v : ℕ → Ω → I → ℝ}

theorem rule (k : Kernel μ F P T) (hx : ∀ x, Prob (X x)) :
    ∃ z ∈ table (ℕ × H) I, ∀ t < T, Post μ X (F t) (fun x => z (t,F t x)) := by
  let Y := fun t x i => E (P t x) (fun y => X y i)
  have py (t : ℕ) (ht : t < T) (x : Ω) : Prob (Y t x) := mix_prob (k.valid t ht x) hx
  let z := fun h : ℕ × H => if e : h.1 < T ∧ ∃ x, F h.1 x = h.2
    then Y h.1 e.2.choose else Pi.single (Classical.arbitrary I) 1
  have valid : z ∈ table (ℕ × H) I := by
    intro h _
    unfold z
    split
    · rename_i e;exact py _ e.1 _
    · exact single_mem_stdSimplex ℝ _
  refine ⟨z,valid,?_⟩
  intro t ht
  have eq (x : Ω) : z (t,F t x) = Y t x := by
    have e : t < T ∧ ∃ y, F t y = F t x := ⟨ht,x,rfl⟩
    dsimp only [z]
    rw [dif_pos e]
    unfold Y
    rw [k.known t ht _ _ e.2.choose_spec]
  refine ⟨fun x => valid _ (Set.mem_univ _),fun x y e => by rw [e],?_⟩
  intro i g hg
  simp only [eq,Y]
  simpa only [mul_comm] using k.apply t ht (fun y => X y i) g hg

theorem prior (hμ : Prob μ) (hF : ∀ u t, u ≤ t → Known (F t) (F u))
    (hx : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (bounded : ∀ t < T, ∀ x i, v t x i ∈ Set.Icc (0:ℝ) 1)
    (fit : ∀ t < T, ∀ x, w x ≤ E (X x) (v t x))
    (known : ∀ t < T, Known (F (t+1)) (v t))
    (ht : 0 < T) (hnt : T ≤ Fintype.card I) :
    ∃ z ∈ table (ℕ × H) I,
      E μ (fun x => ∑ t ∈ range T, (w x - E (z (t,F t x)) (v t x))) ≤
        963 * resolution (Fintype.card I) T := by
  obtain ⟨_,k⟩ := kernel_from_range hμ T hF
  obtain ⟨z,hz,p⟩ := rule k hx
  have obs (t : ℕ) (l : t < T) : Known (F (t+1)) (mask (fun _ _ => 1) v t) := by
    intro x y e
    simpa only [mask,if_true] using known t l x y e
  have e := ordinary_total k hx hw bounded fit p (O:=fun _ _ => 1)
    (fun _ _ _ => Or.inr rfl) (fun _ _ _ _ _ => rfl) obs ht hnt
  refine ⟨z,hz,?_⟩
  rw [E_range]
  simpa only [ordinaryLoss,one_mul] using e

#print axioms rule
#print axioms prior
end
end Batch2.Online

