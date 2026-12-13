import J5Bellman
import J5TiltLaw
namespace J5Hard
open Matched J5Hull Finset Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J] {k n N : ℕ}

variable [NeZero k]

theorem mass_pos : 0 < mass k J :=
  lt_of_lt_of_le (by have := NeZero.pos k; positivity) (vital (NeZero.pos k))

def prior (k : ℕ) [NeZero k] (J : Type) [Fintype J] [Nonempty J] (f : Hidden k J → ℝ)
    (positive : ∀ z, 0 ≤ f z) (norm : (fair k J).E f = mass k J) : Law (Hidden k J) where
  wt z := ((fair k J).wt z * f z) / mass k J
  nn z := div_nonneg (mul_nonneg ((fair k J).nn _) (positive z)) mass_pos.le
  norm := by
    rw [←sum_div]
    exact (congrArg (· / mass k J) norm).trans (div_self mass_pos.ne')

def minus (k : ℕ) [NeZero k] (J : Type) [Fintype J] [Nonempty J] : Law (Hidden k J) :=
  prior k J negS (fun _ => le_max_right _ _) dual

def plus (k : ℕ) [NeZero k] (J : Type) [Fintype J] [Nonempty J] : Law (Hidden k J) :=
  prior k J posS (fun _ => le_max_right _ _) rfl

theorem equal (g : Hidden k J → ℝ) (f : Hidden k J → ℝ)
    (positive : ∀ z, 0 ≤ f z) (norm : (fair k J).E f = mass k J) :
    mass k J * (prior k J f positive norm).E g =
      (fair k J).E (fun z => f z * g z) := by
  rw [Law.E,Law.E,mul_sum]
  apply sum_congr rfl
  intro z _
  change mass k J * (((fair k J).wt z * f z / mass k J) * g z) = _
  rw [←mul_assoc,mul_div_cancel₀ _ mass_pos.ne',mul_assoc]

theorem diff (g : Hidden k J → ℝ) :
    (fair k J).E (fun z => S z * g z) =
      mass k J * ((plus k J).E g - (minus k J).E g) := by
  erw [mul_sub,plus,minus,equal,equal,Law.sub]
  congr 1
  funext z
  rw [←sub_mul]
  congr 1
  simp only [posS,negS,max_def]
  split_ifs <;>linarith

theorem mild {z : Hidden k J} (h : 0 < (minus k J).wt z) : S z ≤ 0 := by
  by_contra! e
  have h0 : negS z = 0 := max_eq_right (by linarith)
  simp [minus,prior,h0] at h

theorem rare :
    (plus k J).E (fun z => flag (S z < √(k:ℝ)/512)) ≤ 1/32 := by
  apply le_of_mul_le_mul_left _ (mass_pos (k:=k) (J:=J))
  erw [plus,equal]
  have a (z : Hidden k J) : posS z * flag (S z < √(k:ℝ)/512) ≤ √(k:ℝ)/512 := by
    by_cases h : S z < √(k:ℝ)/512
    · rw [flag_yes h,mul_one]; exact max_le h.le (by positivity)
    rw [flag_no h,mul_zero];positivity
  refine ((fair k J).mono a).trans ?_
  rw [Law.const]; linarith [vital (J:=J) (NeZero.pos k)]

def limit (k : ℕ) (J : Type) [Fintype J] := (k:ℝ)*width J/10^7
theorem limit_pos : 0 < limit k J := by
  have := NeZero.pos k
  have : 0 < width J := width_pos
  unfold limit;positivity

theorem distinguish (G : Hidden k J → Board n) (p : Cell n → Prop) (loc : localInput G p)
    {K : Finset (Cell n)} {t : DT n} (ok : Ok K N t) :
    (plus k J).E (fun z => eval t (G z)) - (minus k J).E (fun z => eval t (G z)) ≤
      1/16 + (2/limit k J) * (minus k J).E (fun z => bill p t (G z)) := by
  let η := √(k:ℝ)/128
  have hk := NeZero.pos k
  have hp : 0 < η := by unfold η;positivity
  have hL : 0 < limit k J := limit_pos
  have cost : η^2/4 + 2*limit k J/width J ≤ η * mass k J/16 := by
    have u : 2*limit k J/width J = 2*(k:ℝ)/10^7 := by
      have : 0 < width J := width_pos
      unfold limit;field_simp
    rw [u]
    have e := mul_le_mul_of_nonneg_left (vital (J:=J) hk) hp.le
    unfold η at *
    linarith only [e,Real.sq_sqrt (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k]
  have a := bellman G p loc ok hp hL (base k J) hL.le le_rfl
  rw [cap,clean.1,clean.2] at a
  change (fair k J).E _ ≤ _ at a
  have pay := equal (fun z => bill p t (G z)) negS
    (fun _ => le_max_right _ _) (dual (k:=k) (J:=J))
  change mass k J * (minus k J).E _ = _ at pay
  unfold net at a
  simp only [sub_self,zero_add,←Law.sub,mul_assoc η (S _),Law.smul] at a
  rw [diff,← pay] at a
  apply le_of_mul_le_mul_left _ (mul_pos hp (mass_pos (k:=k) (J:=J)))
  simp only [div_eq_mul_inv] at a cost ⊢
  linarith only [a,cost]

#print axioms distinguish
#print axioms rare
end
end J5Hard