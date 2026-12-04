import FrontHistory

/-! A stage appends its empirical policies and measured response vectors at
the current time. Earlier coordinates survive unchanged. This gives the
same full table of retrospective cuts used by the online center proof. -/
namespace Paper01.FrontHistory
open Upper.IntervalSolver

variable {n : ℕ}

theorem prefix_restrict {i j : ℕ} {h k : Hist n}
    (hij : i ≤ j) (p : Prefix j h k) : Prefix i h k :=
  fun t ht => p t (lt_of_lt_of_le ht hij)

theorem prefix_trans {i : ℕ} {h k l : Hist n}
    (p : Prefix i h k) (q : Prefix i k l) : Prefix i h l := by
  intro j hj
  obtain ⟨a,b,c,d⟩ := p j hj
  obtain ⟨a',b',c',d'⟩ := q j hj
  exact ⟨a.trans a',b.trans b',c.trans c',d.trans d'⟩

theorem observed_prefix {A : Fin n → Fin n → ℝ} {h k : Hist n}
    {i j : ℕ} (le : i ≤ j) (p : Prefix i h k) (q : Observed A k j) :
    Observed A h i := by
  intro t ht
  obtain ⟨hx,hy,hr,hc⟩ := p t ht
  simpa only [hx,hy,hr,hc] using q t (ht.trans_le le)

theorem put_here (h : Hist n) (t : ℕ) (x y : Mix (Fin n)) (r c : Fin n → ℝ) :
    (put h t x y r c).xs t = x ∧ (put h t x y r c).ys t = y ∧
    (put h t x y r c).rowPay t = r ∧ (put h t x y r c).colPay t = c := by
  simp [put]

theorem run_prefix (T : ℕ) (h : ℕ → Hist n) (x y : ℕ → Mix (Fin n))
    (r c : ℕ → Fin n → ℝ)
    (step : ∀ i<T, h (i+1) = put (h i) i (x i) (y i) (r i) (c i)) :
    ∀ i≤T, Prefix i (h i) (h T) := by
  induction T with
  | zero =>
    intro i hi j hj
    omega
  | succ T ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | lt
    · exact fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
    · have it : i ≤ T := by omega
      apply prefix_trans (ih (fun j hj => step j (by omega)) i it)
      rw [step T (by omega)]
      exact prefix_restrict it (put_prefix T (h T) _ _ _ _)

theorem final_entry (T : ℕ) (h : ℕ → Hist n) (x y : ℕ → Mix (Fin n))
    (r c : ℕ → Fin n → ℝ)
    (step : ∀ i<T, h (i+1) = put (h i) i (x i) (y i) (r i) (c i))
    {i : ℕ} (hi : i<T) :
    (h T).xs i = x i ∧ (h T).ys i = y i ∧ (h T).rowPay i = r i ∧ (h T).colPay i = c i := by
  have p := run_prefix T h x y r c step (i+1) (by omega) i (by omega)
  obtain ⟨hx,hy,hr,hc⟩ := p
  rw [← hx,← hy,← hr,← hc,step i hi]
  exact put_here ..

theorem run_invariant (A : Fin n → Fin n → ℝ) (T : ℕ) (h : ℕ → Hist n)
    (x y : ℕ → Mix (Fin n)) (r c : ℕ → Fin n → ℝ)
    (step : ∀ i<T, h (i+1) = put (h i) i (x i) (y i) (r i) (c i))
    (seenR : ∀ i<T, ∀ j, r i j = mean (y i) (A j))
    (seenC : ∀ i<T, ∀ j, c i j = mean (x i) (fun l => A l j)) :
    (∀ i≤T, Prefix i (h i) (h T)) ∧ Observed A (h T) T := by
  refine ⟨run_prefix T h x y r c step, ?_⟩
  intro i hi
  obtain ⟨hx,hy,hr,hc⟩ := final_entry T h x y r c step hi
  simpa only [hx,hy,hr,hc] using And.intro (seenR i hi) (seenC i hi)

#print axioms run_invariant
#print axioms final_entry
end Paper01.FrontHistory
