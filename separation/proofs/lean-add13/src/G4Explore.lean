import G4Block
import G4Potential
import G4Rate
import G4Lower

/-! A public-history algorithm. A block takes 2n observations. The final
    played action is the average of the internal iterates. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
open Real Filter
open scoped Classical
noncomputable section
variable {n b : ℕ} [NeZero n] {s ρ : ℝ}

theorem explore {η : ℝ} (he : 0<η) (hs : η ≤ 1/16) (s : ℝ) (t : ℕ)
    (p : Actions n) (l : List (Actions n)) (hp : Interior p) (h : 0 < l.length+t) :
    ∃ alg : Strategy n, ∀ M : Loss n, (∀ i j, |M i j| ≤ 1) →
      1-scoreSign alg M s (2*n*t) [] ≤ budget M p l s η t := by
  induction t generalizing p l with
  | zero =>
    have nz := List.length_pos_iff.mp (by simpa using h : 0 < l.length)
    refine ⟨fun _ => average l nz,fun M _ => ?_⟩
    rw [Nat.mul_zero,scoreSign]
    exact terminal M l nz hp he s
  | succ t ih =>
    have family : ∀ u v : Fin n → ℝ, ∃ alg : Strategy n,
        (∀ i, |u i| ≤ 1) → (∀ i, |v i| ≤ 1) →
        ∀ M : Loss n, (∀ i j, |M i j| ≤ 1) →
        1-scoreSign alg M s (2*n*t) [] ≤ budget M (update p η u v) (p::l) s η t := by
      intro u v
      by_cases ok : (∀ i, |u i| ≤ 1) ∧ (∀ i, |v i| ≤ 1)
      · obtain ⟨k,z⟩ := ih (update p η u v) (p::l) (update_pos hp he hs ok.1 ok.2)
          (by rw [List.length_cons]; omega)
        exact ⟨k,fun _ _ => z⟩
      exact ⟨fun _ => p,fun a b => False.elim (ok ⟨a,b⟩)⟩
    choose k hk using family
    obtain ⟨alg,run⟩ := block_run p k (2*n*t)
    refine ⟨alg,fun M hm => ?_⟩
    obtain ⟨ι,fi,P,u,v,hP,hu,hv,eu,ev,eq⟩ := run M hm s
    rw [show 2*n*(t+1) = 2*n+2*n*t by ring,eq]
    refine le_trans (b:=E P (fun a => 1-scoreSign (k (u a) (v a)) M s (2*n*t) []))
      (by rw [E_sub,E_const hP]) ?_
    refine (E_mono hP (fun a => hk (u a) (v a) (hu a) (hv a) M hm)).trans ?_
    unfold budget
    rw [E_sum]
    apply sum_le_sum
    intro i _
    rw [E_sum]
    exact sum_le_sum (fun j _ => pot_step P hP M l u v hp he hs hu hv eu ev s t i j)

theorem sign_upper (hn : 3 ≤ n) (hs : 0<s) (hu : s<1/2) (hp : 0<ρ) (hr : ρ≤1/3) :
    ∃ b : ℕ, reaches n s ρ b ∧
      (b:ℝ) ≤ 3000*(n:ℝ)/s^2 * (log n + log (1/ρ)) := by
  obtain ⟨p,hp',ini⟩ := uniform_start n
  obtain ⟨t,ht,tail,bd⟩ := count_rounds hn hs hu hp hr
  obtain ⟨alg,success⟩ := explore (show 0<s/128 by positivity) (by linarith) s t p []
    hp' (by simpa using ht)
  refine ⟨2*n*t,⟨alg,fun M hm => ?_⟩,bd⟩
  have init : budget M p [] s (s/128) t = (n:ℝ)^4 * exp (-(t:ℝ)*s^2/256) := by
    simp only [budget,pot,gain,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,
      ini,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show s/128*(0-((0:ℝ)+t)*s)+t*64*(s/128)^2 = -(t:ℝ)*s^2/256 by ring]
    ring
  linarith only [success M hm,init,tail]

#print axioms explore
#print axioms sign_upper
end
end Review.Manuscript.Observed
