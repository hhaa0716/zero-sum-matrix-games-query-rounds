import FrontGrid

/-! Readout for a localized parallel grid.  The two outer signs represent an
already certified interval for the value.  Interior signs need not be monotone. -/
namespace Paper01.DiagWindowDecode

open Upper.IntervalSolver
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def grid (lo hi : ℝ) (M : ℕ) (i : Fin (M+1)) : ℝ :=
  lo + (i.val:ℝ)*((hi-lo)/(M:ℝ))

private def column : Reply I J → Prop
  | .inl _ => False
  | .inr _ => True

private def columnAt (M : ℕ) (r : Fin (M+1) → Reply I J) (i : ℕ) : Prop :=
  if i=0 then False else if h : i<M then column (r ⟨i, by omega⟩) else True

private def cut (M : ℕ) (r : Fin (M+1) → Reply I J) : ℕ := by
  classical
  exact Nat.find (show ∃ j, columnAt M r j from ⟨M+1, by simp [columnAt]⟩)

private theorem cut_spec {M : ℕ} (hM : 0<M) (r : Fin (M+1) → Reply I J) :
    let j := cut M r
    0<j ∧ j≤M ∧ columnAt M r j ∧ ¬ columnAt M r (j-1) := by
  classical
  let ex : ∃ j, columnAt M r j := ⟨M, by simp [columnAt,hM.ne']⟩
  change 0 < Nat.find ex ∧ Nat.find ex ≤ M ∧ columnAt M r (Nat.find ex) ∧
    ¬ columnAt M r (Nat.find ex-1)
  have good := Nat.find_spec ex
  have zero : ¬ columnAt M r 0 := by simp [columnAt]
  have pos := Nat.pos_of_ne_zero (fun heq => zero (heq ▸ good))
  exact ⟨pos, Nat.find_min' ex (by simp [columnAt,hM.ne']), good, Nat.find_min ex (by omega)⟩

def finish (lo hi : ℝ) (M : ℕ) (r : Fin (M+1) → Reply I J) : ℝ :=
  lo + ((cut M r:ℝ) - 1/2)*((hi-lo)/(M:ℝ))

theorem finish_correct {A : I → J → ℝ} (bounded : ∀ i j, A i j ∈ Set.Icc (0:ℝ) 1)
    (x : Mix I) (y : Mix J) {lo hi e : ℝ} {M : ℕ} (hM : 0<M)
    (hlo : lo≤gameValue A) (hhi : gameValue A≤hi) (he : 0≤e)
    (r : Fin (M+1) → Reply I J) (ok : ∀ i, FrontGrid.Good A (grid lo hi M i) e (r i)) :
    |finish lo hi M r - gameValue A| ≤ (hi-lo)/(2*(M:ℝ))+e := by
  classical
  let c := cut M r
  obtain ⟨hc,hm,hcCol,hprev⟩ := cut_spec hM r
  change 0<c at hc
  change c≤M at hm
  change columnAt M r c at hcCol
  change ¬columnAt M r (c-1) at hprev
  let step := (hi-lo)/(M:ℝ)
  have init := sound_initial bounded x y
  have left_bound : lo + ((c:ℝ)-1)*step-e ≤ gameValue A := by
    by_cases h1 : c=1
    · simp only [h1,Nat.cast_one,sub_self,zero_mul,add_zero]
      linarith
    have hn : c-1 ≠ 0 := by omega
    have hlt : c-1 < M := by omega
    let i : Fin (M+1) := ⟨c-1, by omega⟩
    have hs : ¬column (r i) := by simpa [columnAt, hn, hlt, i] using hprev
    have hg := ok i
    cases hr : r i with
    | inl z =>
      rw [hr] at hg
      have h := (bounds_value hg init.2).1
      change lo + ((c-1:ℕ):ℝ)*step-e ≤ gameValue A at h
      rwa [Nat.cast_sub hc,Nat.cast_one] at h
    | inr z => exact False.elim (hs (by rw [hr]; trivial))
  have right_bound : gameValue A ≤ lo+(c:ℝ)*step+e := by
    by_cases hlast : c=M
    · have hm0 : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have hend : (M:ℝ)*step=hi-lo := by dsimp [step]; field_simp
      rw [hlast,hend]
      linarith
    have hlt : c < M := by omega
    let i : Fin (M+1) := ⟨c,by omega⟩
    have hs : column (r i) := by simpa [columnAt,hc.ne',hlt,i] using hcCol
    have hg := ok i
    cases hr : r i with
    | inl z => simp [hr,column] at hs
    | inr z =>
      rw [hr] at hg
      exact (bounds_value init.1 hg).2
  have halfstep : (hi-lo)/(2*(M:ℝ))=step/2 := by dsimp [step]; ring
  rw [halfstep]
  change |(lo + ((c:ℝ)-1/2)*step) - gameValue A| ≤ step/2 + e
  exact abs_le.mpr ⟨by linarith only [right_bound], by linarith only [left_bound]⟩

#print axioms finish_correct
end
end Paper01.DiagWindowDecode
