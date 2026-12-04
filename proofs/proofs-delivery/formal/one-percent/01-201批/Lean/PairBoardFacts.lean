import PairBase
import NearSamplingRows

/-! Payoff certificates for the actual label-and-noise boards. The same
uniform noise count on G certifies the value separation and the required
strategy mass, also for targets below the reciprocal endpoint. -/
namespace Paper01.PairBoardFacts
open Finset PairBase GuardNoisePayoffs HiddenPath.Search
open Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section

variable {n d r m g : ℕ} [NeZero n] [NeZero d]

theorem weak_value (t : ℕ → ℕ) (w : World n d) :
    gameValue (fun i j => (board r t m g false w i j : ℝ)) = 0 := by
  have hcert : HiddenPath.HasValue (board r t m g false w) 0 := by
    refine ⟨HiddenPath.point 0, HiddenPath.point (term w.1), ?_, ?_⟩
    · intro j
      rw [HiddenPath.payoff_point]
      rcases binary r t m g false w 0 j with h | h <;> simp [h]
    · intro i
      simp [HiddenPath.payoff_point, board]
  simpa using Paper01.Upper.OutputMatch.certified_value hcert

private theorem straddles (t : ℕ → ℕ) {q : ℕ} (start : q<t 0) :
    ∀ r, t r ≤ q → ∃ a : Fin r, t (a.val+1) ≤ q ∧ q < t a.val := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro h
    by_cases hr : t r ≤ q
    · obtain ⟨a,ha,ha'⟩ := ih hr
      exact ⟨a.castSucc,ha,ha'⟩
    · exact ⟨Fin.last r,h,lt_of_not_ge hr⟩

omit [NeZero n] in
private theorem low_card (v : Equiv.Perm (Fin n)) (k : ℕ) (hk : k≤n) :
    (low v k).card = k := by
  have eq : low v k = (NearSamplingRows.«prefix» n k).map v.toEmbedding := by
    ext i
    rw [mem_low, mem_map]
    constructor
    · intro h
      exact ⟨v.symm i, (NearSamplingRows.mem_prefix _).2 h, v.apply_symm_apply _⟩
    · rintro ⟨a,ha,rfl⟩
      simpa using (NearSamplingRows.mem_prefix _).1 ha
  rw [eq, card_map]
  exact NearSamplingRows.prefix_card hk

theorem strong_certificate (t : ℕ → ℕ) (w : World n d)
    (hr : 0<r) (hrn : r≤n) (hu : 0<t r) (hun : t r<n)
    (hg : 0<g) (hgm : g≤m) (hgn : g≤n) (good : goodBackground g w) :
    level r (1/(d:ℝ)) ≤ gameValue (fun i j => (board r t m g true w i j : ℝ)) ∧
    ∀ (s : ℝ) (x y : Mixed (Fin n)),
      NearModel.Good (board r t m g true w) s .gap (x,y) →
      level r (1/(d:ℝ))-s ≤ ∑ i ∈ G g w.1, x.weight i := by
  let mark (a : Fin r) := w.1.1.1 ⟨a.val, a.isLt.trans_le hrn⟩
  let anchor := w.1.1.2 ⟨t r,hun⟩
  have hterm : term w.1 ∈ U t r w.1 := by simpa [term,U] using hu
  have hdNat : 1≤d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (1:ℝ)≤d := by exact_mod_cast hdNat
  have hGcard : (G g w.1).card = g := low_card _ _ hgn
  apply GuardPairPayoffs.counted_pair _ (binary r t m g true w)
    (term w.1) (U t r w.1) (G g w.1) (Finset.card_pos.mp (by rw [hGcard]; exact hg))
    anchor (by simp [anchor,U]) mark
  · intro j outside
    have hj : j ≠ term w.1 := fun e => outside (e ▸ hterm)
    have lower : t r ≤ (w.1.1.2.symm j).val := by simpa [U] using outside
    by_cases inner : (w.1.1.2.symm j).val < t 0
    · obtain ⟨a, ha, ha'⟩ := straddles t inner r lower
      have hrow : (w.1.1.1.symm (mark a)).val = a.val := by simp [mark]
      have hone : NearBoards.board r t w.1.1.1 w.1.1.2 false (mark a) j = 1 := by
        rw [NearBoards.board_eq, if_pos]
        exact Or.inl (by simpa only [hrow] using And.intro a.isLt (And.intro ha ha'))
      exact ⟨a,by simp [board,hj,shell,inner,hone]⟩
    · exact ⟨⟨0,hr⟩,by simp [board,hj,shell,inner]⟩
  · intro i
    simp [board]
  · intro j hj i hi
    have hF : i ∈ F m w.1 := by
      exact (mem_low _ _ _).2 (lt_of_lt_of_le ((mem_low _ _ _).1 hi) hgm)
    by_cases eq : j = term w.1 <;> simp [board,eq,hi,hF,hj]
  · exact one_div_le_one_div_of_le zero_lt_one hd |> (by simpa using ·)
  · intro j outside
    have hj : j ≠ term w.1 := fun e => outside (e ▸ hterm)
    have incl : (G g w.1).filter (fun i => hit w.2 (i,j)) ⊆
        (G g w.1).filter (fun i => board r t m g true w i j = 1) := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hG,hh⟩
      exact mem_filter.mpr ⟨hG,by simp [board,hj,hh]⟩
    calc
      (1/(d:ℝ))/2 * ((G g w.1).card : ℝ) = (g:ℝ)/(2*d) := by rw [hGcard]; ring
      _ ≤ _ := (good j).trans (by exact_mod_cast card_le_card incl)

theorem value_separation (t : ℕ → ℕ) (w : World n d)
    (hr : 0<r) (hrn : r≤n) (hu : 0<t r) (hun : t r<n)
    (hg : 0<g) (hgm : g≤m) (hgn : g≤n) (good : goodBackground g w)
    {s : ℝ} (hs : s≤1/((r:ℝ)+1)) :
    s < gameValue (fun i j => (board r t m g true w i j : ℝ)) -
      gameValue (fun i j => (board r t m g false w i j : ℝ)) := by
  have hdn : 1≤d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (1:ℝ)≤d := by exact_mod_cast hdn
  have hp : 1/(d:ℝ)≤1 := by simpa using one_div_le_one_div_of_le zero_lt_one hd
  have margins := margin hr (show 0 < 1/(d:ℝ) by positivity) hp
  rw [weak_value t w,sub_zero]
  exact lt_of_lt_of_le (by linarith [margins.1, margins.2])
    (strong_certificate t w hr hrn hu hun hg hgm hgn good).1

theorem separated (t : ℕ → ℕ) (w : World n d)
    (hr : 0<r) (hrn : r≤n) (hu : 0<t r) (hun : t r<n)
    (hg : 0<g) (hgm : g≤m) (hgn : g≤n) (good : goodBackground g w)
    {s : ℝ} (hs : s≤1/((r:ℝ)+1)) (z : ℝ) :
    NearModel.Good (board r t m g false w) (s/2) .value z →
      ¬ NearModel.Good (board r t m g true w) (s/2) .value z := by
  intro hw ha
  change |z-gameValue _| ≤ s/2 at hw ha
  linarith [(abs_le.mp hw).2,(abs_le.mp ha).1,
    value_separation t w hr hrn hu hun hg hgm hgn good hs]

theorem gap_mass (t : ℕ → ℕ) (w : World n d)
    (hr : 0<r) (hrn : r≤n) (hu : 0<t r) (hun : t r<n)
    (hg : 0<g) (hgm : g≤m) (hgn : g≤n) (good : goodBackground g w)
    {s : ℝ} (hs : s≤1/((r:ℝ)+1)) (x y : Mixed (Fin n)) :
    NearModel.Good (board r t m g true w) s .gap (x,y) →
      (r:ℝ)*(1/(d:ℝ))/(2*((r:ℝ)+1)^2) ≤ ∑ i ∈ G g w.1, x.weight i := by
  intro success
  have hdn : 1≤d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (1:ℝ)≤d := by exact_mod_cast hdn
  have hp : 1/(d:ℝ)≤1 := by simpa using one_div_le_one_div_of_le zero_lt_one hd
  have improve := (margin hr (show 0<1/(d:ℝ) by positivity) hp).2
  apply le_trans _ ((strong_certificate t w hr hrn hu hun hg hgm hgn good).2 s x y success)
  linarith

#print axioms weak_value
#print axioms strong_certificate
#print axioms value_separation
#print axioms separated
#print axioms gap_mass
end
end Paper01.PairBoardFacts
