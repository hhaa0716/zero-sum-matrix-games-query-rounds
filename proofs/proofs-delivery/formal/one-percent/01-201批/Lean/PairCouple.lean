import PairAdaptive
import PairShell

namespace Paper01.PairAdaptive
open NearSimulation Adaptive PairBase Finset
open scoped Classical
noncomputable section
variable {n d r : ℕ} [NeZero n] [NeZero d] {t : ℕ → ℕ}

private theorem early_answer (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a)
    (hpos : 0 < t r) {m g j : ℕ} (hgm : g ≤ m) (early : j < 2*r+1)
    (w : PairBase.World n d) (q : Cell n) (bit : Bool)
    (safe : ¬ rowcol r t m g j w.1 q)
    (mask : ¬ (q.2 = term w.1 ∧ w.2 q = 0)) :
    sim r t m w j q = board r t m g bit w q.1 q.2 := by
  have hs : ¬ GuardReplay.region r (t 0) t w.1.1 j q := fun h =>
    safe (by simpa [rowcol,early] using Or.inl (b:=((w.1.2.symm q.1).val<m ∧
      (w.1.1.2.symm q.2).val<t r)) h)
  have hn : ¬ (q.1 ∈ F m w.1 ∧ q.2 ∈ U t r w.1) := by
    intro ⟨hi,hj⟩
    apply safe
    simp only [rowcol,early,if_pos]
    exact Or.inr ⟨(mem_low ..).mp hi,(mem_low ..).mp hj⟩
  have shellEq := PairShell.shell_answer anti w.1 j q hs
  by_cases hterm : q.2 = term w.1
  · have zne : w.2 q ≠ 0 := fun h => mask ⟨hterm,h⟩
    have termU : term w.1 ∈ U t r w.1 := by simpa [term,U] using hpos
    have notF : q.1 ∉ F m w.1 := fun h => hn ⟨h,hterm ▸ termU⟩
    have notG : q.1 ∉ G g w.1 := fun h =>
      notF ((mem_low ..).mpr (lt_of_lt_of_le ((mem_low ..).mp h) hgm))
    have sz : shell r t w.1 q = 0 := by
      rcases q with ⟨i,j'⟩
      change j' = _ at hterm
      subst j'
      exact PairShell.shell_terminal anti hpos w.1 i
    simp [sim,reply,early,shellEq,sz,zne,board,hterm,notG]
  · simp [sim,reply,early,shellEq,board,hterm,hn,hit]

/-- Along every simulated path outside the common finite exception, each
queried answer equals its real counterpart. This handles all padded round
horizons including stopping strictly before the last batch. -/
theorem agrees (anti : ∀ a b, a ≤ b → b ≤ r → t b ≤ t a) (hpos : 0 < t r)
    {m g : ℕ} (hgm : g ≤ m) (ask : Rule (Cell n) ℚ) (B R : ℕ)
    (hr : R ≤ 2*r+2) (w : PairBase.World n d)
    (outside : w ∉ badWorlds r t m g ask B) (bit : Bool) :
    run (capped ask B) (sim r t m w) R =
      run (capped ask B) (fun _ q => board r t m g bit w q.1 q.2) R := by
  apply run_eq_on_simulated_queries
  intro j hj q hq
  have safe : ¬ rowcol r t m g j w.1 q := fun bad =>
    outside (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨⟨j,by omega⟩,q,hq,bad⟩⟩))
  by_cases early : j < 2*r+1
  · apply early_answer anti hpos hgm early w q bit safe
    intro masked
    exact outside (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨⟨j,early⟩,q,hq,masked⟩⟩))
  · rw [last_weak r t m g w j (le_of_not_gt early)]
    by_cases hterm : q.2 = term w.1
    · have hng : q.1 ∉ G g w.1 := by
        intro h
        apply safe
        simpa only [rowcol,early,if_false,term] using And.intro ((mem_low ..).mp h) hterm.symm
      simp [board,hterm,hng]
    · simp [board,hterm]

#print axioms agrees
end
end Paper01.PairAdaptive
