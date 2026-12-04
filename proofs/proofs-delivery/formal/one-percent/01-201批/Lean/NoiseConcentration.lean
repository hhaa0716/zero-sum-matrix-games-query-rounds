import NoiseLaplace
import NoiseExponential

/-! Counting proof of the lower tail for the number of zero labels among
fixed cells of a uniform finite noise table, simultaneously over all columns. -/
namespace Paper01.Full201.Noise
open Finset
open scoped Classical
noncomputable section

private theorem small_count {C : Type*} [Fintype C] [DecidableEq C] (S : Finset C) (d : ℕ) [NeZero d] :
    ((univ.filter (fun z : C → Fin d =>
      ((S.filter (fun q => (z q).val = 0)).card:ℝ) < (S.card:ℝ)/(2*d))).card : ℝ)
      ≤ Fintype.card (C → Fin d)*Real.exp (-(S.card:ℝ)/(8*d)) := by
  classical
  let X (z : C → Fin d) := (S.filter (fun q => (z q).val = 0)).card
  let D := univ.filter (fun z : C → Fin d => (X z:ℝ) < (S.card:ℝ)/(2*d))
  let h := Real.exp (-(3*(S.card:ℝ))/(8*d))
  let w (z : C → Fin d) := (1/2:ℝ)^(X z)
  have hw (z : C → Fin d) : w z =
      ∏ q ∈ S, (if (z q).val = 0 then (1/2:ℝ) else 1) := by
    rw [← prod_filter]
    simp [w, X]
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have bounded : (D.card:ℝ) * h ≤
      (Fintype.card (C → Fin d):ℝ)*Real.exp (-(S.card:ℝ)/(2*d)) := calc
    _ = ∑ _z ∈ D, h := by simp
    _ ≤ ∑ z ∈ D, w z := sum_le_sum fun z hz =>
      exp_le_weight S.card d (X z) hd (mem_filter.mp hz).2
    _ ≤ ∑ z, w z := sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun z _ _ => by dsimp [w]; positivity)
    _ = _ := by
      simp_rw [hw]
      exact sum_laplace (d := d) S
    _ ≤ _ := mul_le_mul_of_nonneg_left (moment_le_exp S.card d hd) (by positivity)
  have factor : Real.exp (-(S.card:ℝ)/(8*d)) * h =
      Real.exp (-(S.card:ℝ)/(2*d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos _ : 0 < h)
  rw [mul_assoc, factor]
  exact bounded

def hitRows {n d : ℕ} (G : Finset (Fin n)) (z : (Fin n × Fin n) → Fin d)
    (j : Fin n) : Finset (Fin n) :=
  G.filter fun i => (z (i,j)).val = 0

def deficient {n : ℕ} (G : Finset (Fin n)) (d : ℕ) :
    Finset ((Fin n × Fin n) → Fin d) :=
  univ.filter fun z => ∃ j : Fin n, ((hitRows G z j).card:ℝ) < (G.card:ℝ)/(2*d)

private theorem column_count {n : ℕ} (G : Finset (Fin n)) (d : ℕ) [NeZero d] (j : Fin n) :
    ((univ.filter (fun z : (Fin n × Fin n) → Fin d =>
      ((hitRows G z j).card:ℝ) < (G.card:ℝ)/(2*d))).card:ℝ) ≤
        (Fintype.card ((Fin n × Fin n) → Fin d):ℝ) * Real.exp (-(G.card:ℝ)/(8*d)) := by
  classical
  let e : Fin n ↪ (Fin n × Fin n) := ⟨fun i => (i,j), fun a b h => congrArg Prod.fst h⟩
  have hit (z : (Fin n × Fin n) → Fin d) :
      (G.map e).filter (fun q => (z q).val = 0) = (hitRows G z j).map e := by
    ext q
    simp only [mem_filter, mem_map, hitRows, e]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩, hz⟩
      exact ⟨i,⟨hi,hz⟩,rfl⟩
    · rintro ⟨i,⟨hi,hz⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hz⟩
  simpa only [hit, card_map] using small_count (G.map e) d

theorem deficient_card {n : ℕ} (G : Finset (Fin n)) (d : ℕ) [NeZero d] :
    ((deficient G d).card:ℝ) ≤ (Fintype.card ((Fin n × Fin n) → Fin d):ℝ) *
      ((n:ℝ) * Real.exp (-(G.card:ℝ)/(8*d))) := by
  classical
  let E (j : Fin n) := univ.filter (fun z : (Fin n × Fin n) → Fin d =>
    ((hitRows G z j).card:ℝ) < (G.card:ℝ)/(2*d))
  have eq : deficient G d = univ.biUnion E := by ext z; simp [deficient,E]
  rw [eq]
  calc
    _ ≤ ∑ j : Fin n, ((E j).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=univ) (t:=E))
    _ ≤ ∑ _j : Fin n, (Fintype.card ((Fin n × Fin n) → Fin d):ℝ) *
          Real.exp (-(G.card:ℝ)/(8*d)) := sum_le_sum fun j _ => column_count G d j
    _ = _ := by simp; ring

#print axioms deficient_card
end
end Paper01.Full201.Noise
