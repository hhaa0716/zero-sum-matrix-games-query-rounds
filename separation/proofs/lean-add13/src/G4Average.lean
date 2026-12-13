import G4Sign

/-! Averaging mixed actions after exploration. Realized histories can be
adaptive. Only the expectations of individual vector coordinates are needed. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def adv (M : Loss n) (p : Actions n) (i j : Fin n) :=
  E p.1.val (fun k => M k j) - E p.2.val (M i)

def gain (M : Loss n) (l : List (Actions n)) (i j : Fin n) :=
  (l.map (fun p => adv M p i j)).sum

theorem gain_cons (M : Loss n) (p : Actions n) (l : List (Actions n)) (i j : Fin n) :
    gain M (p::l) i j = adv M p i j + gain M l i j := by
  simp only [gain,List.map_cons,List.sum_cons]

private abbrev Side (n : ℕ) := {x : Fin n → ℝ // Prob x}

private def tally (f : Actions n → Side n) (l : List (Actions n)) (k : Fin n) :=
  (l.map (fun p => (f p).val k)).sum

private theorem tally_sum (f : Actions n → Side n) (l : List (Actions n)) :
    ∑ k, tally f l k = (l.length:ℝ) := by
  induction l with
  | nil => simp [tally]
  | cons p l ih =>
    simp only [tally,List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons,
      Nat.cast_add,Nat.cast_one,(f p).property.2]
    unfold tally at ih
    rw [ih,add_comm]

private def avMix (f : Actions n → Side n) (l : List (Actions n)) (h : l ≠ []) : Side n := by
  have pos : 0 < (l.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr h)
  refine ⟨fun k => tally f l k / l.length,fun k => div_nonneg ?_ pos.le,?_⟩
  · clear pos h
    induction l with
    | nil => simp [tally]
    | cons p l ih => exact add_nonneg ((f p).property.1 k) ih
  · rw [← sum_div,tally_sum,div_self pos.ne']

def average (l : List (Actions n)) (h : l ≠ []) : Actions n :=
  (avMix Prod.fst l h,avMix Prod.snd l h)

private theorem avMix_E (f : Actions n → Side n) (l : List (Actions n))
    (h : l ≠ []) (g : Fin n → ℝ) :
    (l.length:ℝ) * E (avMix f l h).val g = E (tally f l) g := by
  have pos : 0 < (l.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr h)
  rw [E,E,mul_sum]
  apply sum_congr rfl
  intro k _
  change (l.length:ℝ) * (tally f l k / l.length * g k) = _
  rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']

private theorem tally_E (f : Actions n → Side n) (l : List (Actions n))
    (p : Actions n) (g : Fin n → ℝ) :
    E (tally f (p::l)) g = E (f p).val g + E (tally f l) g := by
  simp only [E,tally,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem average_adv (M : Loss n) (l : List (Actions n)) (h : l ≠ []) (i j : Fin n) :
    (l.length:ℝ) * adv M (average l h) i j = gain M l i j := by
  unfold adv average
  rw [mul_sub,avMix_E,avMix_E]
  clear h
  induction l with
  | nil => simp [gain,E,tally]
  | cons p l ih =>
    rw [gain_cons,tally_E,tally_E,← ih]
    unfold adv
    ring

theorem witness [NeZero n] (M : Loss n) (l : List (Actions n)) (h : l ≠ []) :
    ∃ i j, (l.length:ℝ)*gap M (average l h) = gain M l i j := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup' univ_nonempty
    (fun j => E (average l h).1.val (fun i => M i j))
  obtain ⟨i,_,f⟩ := exists_mem_eq_inf' univ_nonempty
    (fun i => E (average l h).2.val (M i))
  refine ⟨i,j,?_⟩
  rw [gap,e,f]
  exact average_adv M l h i j

private theorem exchange {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → ℝ) (x : κ → ℝ) (u : ι → κ → ℝ) :
    E P (fun a => E x (u a)) = E x (fun k => E P (fun a => u a k)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  ring

theorem linear_adv {ι : Type} [Fintype ι] (P : ι → ℝ) (p : Actions n) (M : Loss n)
    (u v : ι → Fin n → ℝ)
    (hu : ∀ i, E P (fun a => u a i) = E p.2.val (M i))
    (hv : ∀ j, E P (fun a => v a j) = E p.1.val (fun i => M i j)) (i j : Fin n) :
    E P (fun a => u a i - E p.1.val (u a) + E p.2.val (v a) - v a j) = -adv M p i j := by
  rw [E_sub,E_add,E_sub,exchange P p.1.val u,exchange P p.2.val v]
  simp only [hu,hv,adv]
  rw [exchange p.1.val p.2.val M]
  ring

#print axioms average_adv
#print axioms witness
#print axioms linear_adv
end
end Review.Manuscript.Observed
