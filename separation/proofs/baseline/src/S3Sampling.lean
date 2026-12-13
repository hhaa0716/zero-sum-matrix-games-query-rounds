import S3SeedBounds

/-! Union over complete potential action histories, then averaging over
the prior. The resulting seed is a single deterministic one. -/
namespace Thin
open Finset Batch2 Real
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def seedOK (B : (Fin M → Act n) → Finset (Label n)) (u : Seed P) :=
  ∀ f, (∀ i ∈ B f, initial P u i = false) → ((B f).card:ℝ) ≤ (M:ℝ)^4

theorem seed_single (B : (Fin M → Act n) → Finset (Label n)) :
    E (lawSeed P) (fun u => if seedOK P B u then 0 else 1) ≤ 1/16 := by
  let miss := fun (u : Seed P) (f : Fin M → Act n) =>
    if (M:ℝ)^4 < (B f).card then (if avoided P (B f) u then (1:ℝ) else 0) else 0
  have nn (u : Seed P) (f) : 0 ≤ miss u f :=
    ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl
  have point (u : Seed P) : (if seedOK P B u then (0:ℝ) else 1) ≤ ∑ f, miss u f := by
    split
    · exact sum_nonneg fun f _ => nn u f
    · rename_i bad
      unfold seedOK at bad
      push Not at bad
      obtain ⟨f,hf,large⟩ := bad
      have miss' : miss u f = 1 := by
        unfold miss
        rw [if_pos large,if_pos (show avoided P (B f) u from hf)]
      exact miss'.symm.le.trans (single_le_sum (fun j _ => nn u j) (mem_univ f))
  have one (f : Fin M → Act n) :
      E (lawSeed P) (fun u => miss u f) ≤ exp (-((M:ℝ)^3)/2) := by
    by_cases large : (M:ℝ)^4 < (B f).card
    · simpa only [miss,if_pos large] using avoid_large P (B f) large.le
    · simp only [miss,if_neg large,E_const (probSeed P)]
      exact (Real.exp_pos _).le
  apply (E_mono (probSeed P) point).trans
  rw [E_sum]
  apply (sum_le_sum (fun f _ => one f)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact path_count P

theorem seed_good {I : Type} [Fintype I] (p : I → ℝ) (hp : Prob p)
    (B : I → (Fin M → Act n) → Finset (Label n)) :
    ∃ u : Seed P, E p (fun a => if ∀ f, (∀ i ∈ B a f, initial P u i = false) →
      ((B a f).card:ℝ) ≤ (M:ℝ)^4 then 0 else 1) ≤ 1/16 := by
  let bad := fun a u => if seedOK P (B a) u then (0:ℝ) else 1
  have e : E p (fun a => E (lawSeed P) (bad a)) ≤ 1/16 := by
    apply le_trans _ (E_const hp (1/16)).le
    exact E_mono hp fun a => seed_single P (B a)
  rw [exchange p (lawSeed P) bad] at e
  have pos : ∃ u, 0 < lawSeed P u := by
    by_contra! h
    have v := sum_nonpos (s:=univ) (fun u _ => h u)
    linarith [(probSeed P).2]
  obtain ⟨u,hu⟩ := pos
  have ex : ∃ d, E p (fun a => bad a d) ≤ 1/16 := by
    by_contra! greater
    have l : E (lawSeed P) (fun _ => 1/16) <
        E (lawSeed P) (fun d => E p (fun a => bad a d)) :=
      sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_left (greater d).le ((probSeed P).1 d))
        ⟨u,mem_univ _,mul_lt_mul_of_pos_left (greater u) hu⟩
    rw [E_const (probSeed P)] at l
    exact l.not_ge e
  obtain ⟨d,hd⟩ := ex
  refine ⟨d,le_trans ?_ hd⟩
  apply E_mono hp
  intro a
  unfold bad seedOK
  split_ifs <;> norm_num

#print axioms seed_single
#print axioms seed_good
end
end Thin
