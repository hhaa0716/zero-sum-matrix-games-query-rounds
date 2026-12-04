import Mathlib

/-! A public decoder for a value grid whose denominators have a known cap. -/
namespace Paper01.GapRationalReadout
noncomputable section
open scoped Classical

def BoundedFraction (D : ℕ) (v : ℝ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ D ∧ v * (b : ℝ) = a

def precision (D : ℕ) : ℝ := 1 / (4*(D:ℝ)^2)

theorem precision_pos {D : ℕ} (hD : 0 < D) : 0 < precision D := by
  unfold precision
  positivity

theorem precision_le_one {D : ℕ} (hD : 0 < D) : precision D ≤ 1 := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  unfold precision
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg ((D:ℝ)-1)]

private theorem ordered {D : ℕ} {v w : ℝ}
    (hv : BoundedFraction D v) (hw : BoundedFraction D w) (hlt : w<v) :
    1 ≤ (v-w)*(D:ℝ)^2 := by
  obtain ⟨a,b,hb,bd,ha⟩ := hv
  obtain ⟨c,e,he,ed,hc⟩ := hw
  have bpos : (0:ℝ)<b := by exact_mod_cast hb
  have epos : (0:ℝ)<e := by exact_mod_cast he
  have eq : (v-w)*((b:ℝ)*e) = ((a*(e:ℤ)-c*(b:ℤ):ℤ):ℝ) := by
    push_cast
    rw [←ha,←hc]
    ring
  have zpos : (0:ℤ) < a*(e:ℤ)-c*(b:ℤ) := by
    exact_mod_cast (show (0:ℝ)<((a*(e:ℤ)-c*(b:ℤ):ℤ):ℝ) from
      eq ▸ mul_pos (sub_pos.mpr hlt) (mul_pos bpos epos))
  have zone : (1:ℤ) ≤ a*(e:ℤ)-c*(b:ℤ) := by omega
  calc
    (1:ℝ) ≤ ((a*(e:ℤ)-c*(b:ℤ):ℤ):ℝ) := by exact_mod_cast zone
    _ = (v-w)*((b:ℝ)*e) := eq.symm
    _ ≤ (v-w)*(D:ℝ)^2 := by
      rw [sq]
      gcongr

theorem separation {D : ℕ} (hD : 0<D) {r t : ℝ}
    (hr : BoundedFraction D r) (ht : BoundedFraction D t) (hne : r≠t) :
    1/(D:ℝ)^2 ≤ |r-t| := by
  apply (div_le_iff₀ (by positivity)).2
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
    exact ordered ht hr h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact ordered hr ht h

def decode (D : ℕ) (z : ℝ) : ℝ :=
  if h : ∃ r : ℝ, BoundedFraction D r ∧ |z-r| ≤ precision D then h.choose else 0

theorem decode_eq {D : ℕ} (hD : 0<D) {z r : ℝ} (hr : BoundedFraction D r)
    (hz : |z-r| ≤ precision D) : decode D z = r := by
  classical
  have h : ∃ r : ℝ, BoundedFraction D r ∧ |z-r| ≤ precision D := ⟨r,hr,hz⟩
  rw [decode,dif_pos h]
  by_contra ne
  have gap := separation hD h.choose_spec.1 hr ne
  have tri : |h.choose-r| ≤ 2*precision D := by
    calc
      _ ≤ |h.choose-z| + |z-r| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm h.choose z]; linarith [h.choose_spec.2]
  have eq : 1/(D:ℝ)^2 = 4*precision D := by unfold precision; ring
  rw [eq] at gap
  linarith [precision_pos hD]

theorem approximate {D : ℕ} (hD : 0<D) {z v r s : ℝ}
    (hr : BoundedFraction D r) (hz : |z-v| ≤ precision D/2)
    (close : |v-r| ≤ s/2) (hs : s ≤ precision D) :
    |decode D z-v| ≤ s/2 := by
  have near : |z-r| ≤ precision D := by linarith [abs_sub_le z v r]
  rw [decode_eq hD hr near,abs_sub_comm]
  exact close

#print axioms separation
#print axioms decode_eq
#print axioms approximate
end
end Paper01.GapRationalReadout
