import GuardReplay
import GuardCollision
import NearSampling
import NearUnion

/-! Count every collision in an adaptively selected, capped sequence of
guarded batches.  The bound charges only the total length over the trace. -/
namespace Paper01.GuardTraceRisk
open Finset NearSimulation NearBoards Adaptive
open scoped Classical
noncomputable section
variable {n r k : ℕ} {t : ℕ → ℕ}

private theorem first_key (u w : World n) :
    GuardReplay.key k t 0 w = GuardReplay.key k t 0 u := by
  apply (prefixKey_eq (fun _ => n) 0 w u).mpr
  exact ⟨by simp, fun i hi => False.elim (not_le_of_gt i.isLt hi)⟩

private theorem conditional_zero (u : World n) (q : Cell n) (hn : 0<n)
    (hr : r≤n) (hk : k≤n) (p : ℝ) (hp : (r:ℝ)*k/(n*n) ≤ p) :
    ((univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u ∧
      GuardReplay.region r k t w 0 q)).card : ℝ) ≤
      (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u)).card*p := by
  have e : (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u ∧
      GuardReplay.region r k t w 0 q)) =
      (univ.filter (fun w : World n => GuardCollision.Hit r k w q)) := by
    ext w
    exact ⟨fun hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2⟩,
      fun hw => mem_filter.mpr ⟨mem_univ _, first_key u w, (mem_filter.mp hw).2⟩⟩
  have f : (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u)) =
      univ := by
    ext w
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, first_key u w⟩⟩
  rw [e, f, card_univ]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h : ((univ.filter (fun w : World n => GuardCollision.Hit r k w q)).card : ℝ) *
      ((n:ℝ)*n) ≤ ((r:ℝ)*k)*Fintype.card (World n) := by
    exact_mod_cast GuardCollision.one_cell hr hk q
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hn' hn')).mpr
  simpa only [mul_comm (Fintype.card (World n):ℝ)] using h

private theorem conditional_later (h : Thresholds n r t) (hkr : t 1≤k) (hkn : k≤n)
    (hrn : r<n) (m : ℕ) (hm : m+1 < 2*r) (u : World n) (q : Cell n) (p : ℝ)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ) * (GuardReplay.sizes k t (a+1):ℝ) /
      (GuardReplay.sizes k t a:ℝ) ≤ p) :
    ((univ.filter (fun w : World n => GuardReplay.key k t (m+1) w = GuardReplay.key k t (m+1) u ∧
      GuardReplay.region r k t w (m+1) q)).card : ℝ) ≤
      (univ.filter (fun w : World n => GuardReplay.key k t (m+1) w = GuardReplay.key k t (m+1) u)).card*p := by
  let sz := GuardReplay.sizes k t
  have ha : m/2 < r := by omega
  have next : sz (m/2+1) ≤ sz (m/2) := GuardReplay.sizes_mono h hkr _ _ (by omega) (by omega)
  have cap : sz (m/2) ≤ n := (GuardReplay.sizes_mono h hkr 0 (m/2) (by omega) (by omega)).trans hkn
  have last : sz r = 1 := by
    cases r with
    | zero => exact (Nat.lt_irrefl 0 h.positive).elim
    | succ d => exact h.last
  have pos : 0 < sz (m/2) := by
    have lower : sz r ≤ sz (m/2) := GuardReplay.sizes_mono h hkr _ _ ha.le le_rfl
    omega
  have H := NearSampling.cell_count r sz m u q (by omega) hrn next cap pos
  exact H.trans (mul_le_mul_of_nonneg_left (ratio _ ha) (Nat.cast_nonneg _))

def badWorlds (r k : ℕ) (t : ℕ → ℕ) (rounds B : ℕ) (ask : Rule (Cell n) ℚ) : Finset (World n) :=
  univ.filter fun w => ∃ j : Fin rounds,
    ∃ q ∈ (capped ask B) j (run (capped ask B) (GuardReplay.sim r k t w) j),
      GuardReplay.region r k t w j q

/-- Any deterministic entry-query rule, including a fixed private tape.
The probability bound is `B*p` for both real matrix completions. -/
theorem risk_trace (h : Thresholds n r t) (hkr : t 1≤k) (hkn : k≤n) (hrn : r<n)
    (rounds B : ℕ) (hr : rounds ≤ 2*r) (p : ℝ) (hp : 0≤p)
    (first : (r:ℝ)*k/(n*n) ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/((n-r:ℕ):ℝ) * (GuardReplay.sizes k t (a+1):ℝ) /
      (GuardReplay.sizes k t a:ℝ) ≤ p)
    (ask : Rule (Cell n) ℚ) :
    ((badWorlds r k t rounds B ask).card : ℝ) ≤ ((B:ℝ)*p)*Fintype.card (World n) := by
  classical
  let rule := capped ask B
  let batch (j : Fin rounds) (w : World n) := rule j (run rule (GuardReplay.sim r k t w) j)
  let key (j : Fin rounds) (w : World n) := GuardReplay.key k t j w
  let hit (j : Fin rounds) (w : World n) (q : Cell n) := GuardReplay.region r k t w j q
  have visible (j : Fin rounds) (u w : World n) (he : key j u = key j w) :
      batch j u = batch j w := GuardReplay.visible h hkr rule u w (by omega) he
  have conditional (j : Fin rounds) (u : World n) (q : Cell n) :
      ((univ.filter (fun w => key j w = key j u ∧ hit j w q)).card : ℝ) ≤
      (univ.filter (fun w => key j w = key j u)).card * p := by
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => exact conditional_zero u q (h.positive.trans_le h.fit) h.fit hkn p first
    | succ m => exact conditional_later h hkr hkn hrn m (by omega) u q p ratio
  have bud (w : World n) : ∑ j : Fin rounds, (batch j w).length ≤ B := by
    dsimp only [batch,rule]
    rw [sum_fin_batch_lengths]
    exact capped_budget ask B (GuardReplay.sim r k t w) rounds
  have bound := NearUnion.adaptive_union key batch hit p B hp visible (fun j u q _ => by
    convert! conditional j u q using 1 <;> congr!) bud
  rw [show (B:ℝ)*p*Fintype.card (World n) = Fintype.card (World n)*(B:ℝ)*p by ring]
  refine le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  simpa only [badWorlds,mem_filter,mem_univ,true_and,batch,rule,hit] using hw

theorem agrees (h : Thresholds n r t) (hkr : t 1≤k)
    (rounds B : ℕ) (hr : rounds ≤ 2*r) (ask : Rule (Cell n) ℚ) (w : World n)
    (hb : w ∉ badWorlds r k t rounds B ask) (bit : Bool) :
    run (capped ask B) (GuardReplay.sim r k t w) rounds =
      run (capped ask B) (fun _ q => GuardPayoffs.guard r t k w.1 w.2 bit q.1 q.2) rounds := by
  apply GuardReplay.replay h hkr _ w bit rounds hr
  intro j hj q hq hhit
  exact hb (mem_filter.mpr ⟨mem_univ _, ⟨j,hj⟩, q, hq, hhit⟩)

#print axioms risk_trace
#print axioms agrees
end
end Paper01.GuardTraceRisk
