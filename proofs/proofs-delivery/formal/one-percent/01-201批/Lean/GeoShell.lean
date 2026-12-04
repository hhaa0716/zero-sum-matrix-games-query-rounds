import GuardReplay
import GuardCollision
import NearSampling

/-! Conditional shell collisions on each exposed-prefix fiber, for any
positive terminal size and an independent terminal permutation. -/
namespace Paper01.GeoShell
open Finset NearSimulation
open scoped Classical
noncomputable section

variable {n r k : ℕ} {t : ℕ → ℕ} {p : ℝ}

private theorem first_key (u w : World n) :
    GuardReplay.key k t 0 w = GuardReplay.key k t 0 u := by
  apply (prefixKey_eq (fun _ => n) 0 w u).mpr
  exact ⟨by simp, fun i hi => False.elim (not_le_of_gt i.isLt hi)⟩

private theorem first_count (u : World n) (q : Cell n) (hn : 0<n)
    (hr : r≤n) (hk : k≤n) (first : (r:ℝ)*k/(n*n) ≤ p) :
    ((univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u ∧
      GuardReplay.region r k t w 0 q)).card : ℝ) ≤
      (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u)).card*p := by
  have event : (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u ∧
      GuardReplay.region r k t w 0 q)) =
      (univ.filter (fun w : World n => GuardCollision.Hit r k w q)) := by
    ext w
    exact ⟨fun hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2⟩,
      fun hw => mem_filter.mpr ⟨mem_univ _, first_key u w, (mem_filter.mp hw).2⟩⟩
  have fiber : (univ.filter (fun w : World n => GuardReplay.key k t 0 w = GuardReplay.key k t 0 u)) =
      univ := by
    ext w
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, first_key u w⟩⟩
  rw [event, fiber, card_univ]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have bound : ((univ.filter (fun w : World n => GuardCollision.Hit r k w q)).card : ℝ) *
      ((n:ℝ)*n) ≤ ((r:ℝ)*k)*Fintype.card (World n) := by
    exact_mod_cast GuardCollision.one_cell hr hk q
  apply le_trans _ (mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hn' hn')).mpr
  simpa only [mul_comm (Fintype.card (World n):ℝ)] using bound

private theorem card_first {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) :
    (univ.filter (fun z : α × β => P z.1)).card =
    (univ.filter P).card * Fintype.card β := by
  have e : univ.filter (fun z : α × β => P z.1) = (univ.filter P) ×ˢ (univ : Finset β) := by
    ext z
    simp
  rw [e, card_product, card_univ]

/-- A fixed physical query hits the current shell on at most a fraction
`p` of each fiber, including the last batch indexed by `2*r`. -/
theorem conditional (hr : 0<r) (hrn : r<n) (hk : k≤n) (hu : 0<t r)
    (hmon : ∀ a b, a≤b → b≤r → GuardReplay.sizes k t b ≤ GuardReplay.sizes k t a)
    (first : (r:ℝ)*k/(n*n) ≤ p)
    (ratio : ∀ a < r, (r:ℝ)/(n-r:ℕ) * (GuardReplay.sizes k t (a+1):ℝ) /
      (GuardReplay.sizes k t a:ℝ) ≤ p)
    (j : ℕ) (hj : j≤2*r) (u : World n × Equiv.Perm (Fin n)) (q : Cell n) :
    ((univ.filter (fun w : World n × Equiv.Perm (Fin n) =>
      GuardReplay.key k t j w.1 = GuardReplay.key k t j u.1 ∧
      GuardReplay.region r k t w.1 j q)).card : ℝ) ≤
    (univ.filter (fun w : World n × Equiv.Perm (Fin n) =>
      GuardReplay.key k t j w.1 = GuardReplay.key k t j u.1)).card*p := by
  let fiber := fun w : World n => GuardReplay.key k t j w = GuardReplay.key k t j u.1
  let collision := fun w : World n => fiber w ∧ GuardReplay.region r k t w j q
  have bound : ((univ.filter collision).card : ℝ) ≤ (univ.filter fiber).card * p := by
    dsimp only [collision, fiber]
    cases j with
    | zero => exact first_count u.1 q (by omega) hrn.le hk first
    | succ m =>
      let sz := GuardReplay.sizes k t
      have ha : m/2 < r := by omega
      have next : sz (m/2+1) ≤ sz (m/2) := hmon _ _ (by omega) (by omega)
      have cap : sz (m/2) ≤ n := (hmon 0 (m/2) (by omega) ha.le).trans hk
      have last : 0 < sz r := by
        cases r with
        | zero => omega
        | succ _ => exact hu
      have pos := last.trans_le (hmon _ _ ha.le le_rfl)
      have sample := NearSampling.cell_count r sz m u.1 q (by omega) hrn next cap pos
      exact sample.trans (mul_le_mul_of_nonneg_left (ratio _ ha) (Nat.cast_nonneg _))
  change ((univ.filter (fun w : World n × Equiv.Perm (Fin n) => collision w.1)).card : ℝ) ≤
    (univ.filter (fun w : World n × Equiv.Perm (Fin n) => fiber w.1)).card * p
  have two := mul_le_mul_of_nonneg_right bound
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Equiv.Perm (Fin n))))
  rw [mul_right_comm _ p, ← Nat.cast_mul, ← Nat.cast_mul] at two
  convert! two using 1
  · norm_cast
    convert! card_first (β := Equiv.Perm (Fin n)) collision using 1 <;> congr!
  · congr 1
    norm_cast
    convert! card_first (β := Equiv.Perm (Fin n)) fiber using 1 <;> congr!

#print axioms conditional
end
end Paper01.GeoShell
