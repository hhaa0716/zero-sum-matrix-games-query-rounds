import GeoShell
import GeoRectangle

/-! Conditional counts for the geometry of the guarded, noisy terminal
pair. The trajectory fixes only an old-shell permutation prefix before
the last batch. The auxiliary row permutation is independent throughout. -/
namespace Paper01.Geo
open Finset NearSimulation
open scoped Classical
noncomputable section

abbrev Label (n : ℕ) := World n × Equiv.Perm (Fin n)

def key {n : ℕ} (k : ℕ) (t : ℕ → ℕ) (j : ℕ) (z : Label n) :=
  GuardReplay.key k t j z.1

def fiber {n : ℕ} (k : ℕ) (t : ℕ → ℕ) (j : ℕ) (v : Label n) : Finset (Label n) :=
  univ.filter (fun z : Label n => key k t j z = key k t j v)

def count {n : ℕ} (k : ℕ) (t : ℕ → ℕ) (j : ℕ) (v : Label n) (E : Label n → Prop) : ℝ :=
  (univ.filter (fun z : Label n => key k t j z = key k t j v ∧ E z)).card

structure Shape (n r k : ℕ) (t : ℕ → ℕ) : Prop where
  hr : 0 < r
  hrn : r < n
  hkn : k ≤ n
  positive : 0 < t r
  mono : ∀ a b, a ≤ b → b ≤ r → GuardReplay.sizes k t b ≤ GuardReplay.sizes k t a

variable {n r k : ℕ} {t : ℕ → ℕ}

private def width (n k : ℕ) (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | m+1 => GuardReplay.sizes k t (m/2)

private theorem filter_decider {α : Type*} (p : α → Prop) (a b : DecidablePred p) :
    @Finset.filter α p a = @Finset.filter α p b := by
  rw [Subsingleton.elim a b]

private theorem last_size (h : Shape n r k t) : GuardReplay.sizes k t r = t r := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 h.hr).elim
  | succ d => rfl

private theorem early_range (h : Shape n r k t) (j : ℕ) (hj : j≤2*r) :
    GuardReplay.sizes k t (r-1) ≤ width n k t j ∧ width n k t j ≤ n := by
  cases j with
  | zero => exact ⟨(h.mono 0 (r-1) (by omega) (by omega)).trans h.hkn,le_rfl⟩
  | succ m =>
    exact ⟨h.mono (m/2) (r-1) (by omega) (by omega),
      (h.mono 0 (m/2) (by omega) (by omega)).trans h.hkn⟩

private theorem early_min (h : Shape n r k t) :
    t r ≤ GuardReplay.sizes k t (r-1) := by
  rw [←last_size h]
  exact h.mono (r-1) r (by omega) le_rfl

variable [NeZero n]

private theorem rectangle (j : ℕ) (v : Label n) (q : Cell n) (f u : ℕ)
    (hu : u ≤ width n k t j) (hcap : width n k t j ≤ n) (hpos : 0 < width n k t j) :
    count k t j v (fun z => (z.2.symm q.1).val < f ∧ (z.1.2.symm q.2).val < u) ≤
      (fiber k t j v).card * ((f:ℝ)/n*u/(width n k t j:ℝ)) := by
  cases j with
  | zero =>
    unfold count fiber key
    simp only [GuardReplay.key,width]
    convert! GeoRectangle.cell_count (fun _ => n) 0 v.1 q f u hu hcap hpos using 1
    congr!
    exact filter_decider _ _ _
  | succ m =>
    unfold count fiber key
    simp only [GuardReplay.key,width]
    convert! GeoRectangle.cell_count (GuardReplay.sizes k t) m v.1 q f u hu hcap hpos using 1
    congr!
    exact filter_decider _ _ _

theorem rect_early (h : Shape n r k t) (j : ℕ) (hj : j ≤ 2*r)
    (v : Label n) (q : Cell n) (m : ℕ) :
    count k t j v (fun z => (z.2.symm q.1).val < m ∧ (z.1.2.symm q.2).val < t r) ≤
      (fiber k t j v).card * ((m:ℝ)/n*(t r:ℝ)/(GuardReplay.sizes k t (r-1):ℝ)) := by
  obtain ⟨hlo,hhi⟩ := early_range h j hj
  have hs := early_min h
  have hpos : 0 < GuardReplay.sizes k t (r-1) := h.positive.trans_le hs
  have H := rectangle j v q m (t r) (hs.trans hlo) hhi (hpos.trans_le hlo)
  exact H.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hpos) (by exact_mod_cast hlo))
      (Nat.cast_nonneg _))

private theorem singleton_iff (z : Label n) (q : Cell n) :
    (z.1.2.symm q.2).val < 1 ↔ z.1.2 0 = q.2 := by
  have h : (z.1.2.symm q.2).val < 1 ↔ z.1.2.symm q.2 = 0 := by
    constructor
    · intro hl
      apply Fin.ext
      change _ = 0
      omega
    · intro he
      rw [he]
      exact Nat.zero_lt_one
  rw [h]
  constructor
  · intro he
    rw [←he, Equiv.apply_symm_apply]
  · intro he
    rw [←he, Equiv.symm_apply_apply]

theorem terminal_early (h : Shape n r k t) (j : ℕ) (hj : j ≤ 2*r)
    (v : Label n) (q : Cell n) :
    count k t j v (fun z => z.1.2 0 = q.2) ≤
      (fiber k t j v).card * (1/(GuardReplay.sizes k t (r-1):ℝ)) := by
  obtain ⟨hlo,hhi⟩ := early_range h j hj
  have hpos : 0 < GuardReplay.sizes k t (r-1) := h.positive.trans_le (early_min h)
  have H := rectangle j v q n 1 (hpos.trans_le hlo) hhi (hpos.trans_le hlo)
  have e : (fun z : Label n => (z.2.symm q.1).val < n ∧ (z.1.2.symm q.2).val < 1) =
      (fun z : Label n => z.1.2 0 = q.2) := by
    funext z
    apply propext
    exact (and_iff_right (z.2.symm q.1).isLt).trans (singleton_iff z q)
  rw [e] at H
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [div_self hn, Nat.cast_one, mul_one] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hlo))
      (Nat.cast_nonneg _))

theorem final_discrepancy (h : Shape n r k t) (v : Label n) (q : Cell n) (g : ℕ) :
    count k t (2*r+1) v (fun z => (z.2.symm q.1).val < g ∧ z.1.2 0 = q.2) ≤
      (fiber k t (2*r+1) v).card * ((g:ℝ)/n/(t r:ℝ)) := by
  have e : width n k t (2*r+1) = t r := by
    change GuardReplay.sizes k t ((2*r)/2) = _
    rw [show 2*r/2 = r by omega,last_size h]
  have htr : t r ≤ n := (early_min h).trans (early_range h 0 (by omega)).1
  have H := rectangle (2*r+1) v q g 1 (e ▸ h.positive) (e ▸ htr) (e ▸ h.positive)
  have ev : (fun z : Label n => (z.2.symm q.1).val < g ∧ (z.1.2.symm q.2).val < 1) =
      (fun z : Label n => (z.2.symm q.1).val < g ∧ z.1.2 0 = q.2) := by
    funext z
    exact propext (and_congr_right fun _ => singleton_iff z q)
  simpa only [ev,e,Nat.cast_one,mul_one] using H

omit [NeZero n] in
theorem shell_early (h : Shape n r k t) (j : ℕ) (hj : j ≤ 2*r) (v : Label n)
    (q : Cell n) (p : ℝ) (_hp : 0≤p) (first : (r:ℝ)*k/(n*n)≤p)
    (ratio : ∀ a<r, (r:ℝ)/((n-r:ℕ):ℝ)*(GuardReplay.sizes k t (a+1):ℝ)/
      (GuardReplay.sizes k t a:ℝ)≤p) :
    count k t j v (fun z => GuardReplay.region r k t z.1 j q) ≤ (fiber k t j v).card*p := by
  unfold count fiber key
  convert! GeoShell.conditional h.hr h.hrn h.hkn h.positive h.mono first ratio j hj v q using 1

#print axioms rect_early
#print axioms terminal_early
#print axioms final_discrepancy
#print axioms shell_early
end
end Paper01.Geo
