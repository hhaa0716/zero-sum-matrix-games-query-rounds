import GapRadHinge

/-! Finite intersection keeps the sampled strategy common to all opponents,
including an infinite local strategy set. Signed mixtures of any finite
list of such opponents preserve the prescribed shell mass bounds. -/
namespace Paper01.GapRad
open Finset Paper01.DenseSampling
open scoped Classical

variable {V J K : Type*} [Fintype J] [Fintype K] [Nonempty K]

theorem arbitrary_opponents_of_hinge (A : V → J → ℝ) (p : J → ℝ) (sample : K → J)
    (D ρ : ℝ) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hA : ∀ v j, |A v j| ≤ 1)
    (event : ∀ F : Finset V, ∀ z : F → ℝ, (∑ i, |z i|) ≤ 1 →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (∑ j, p j * max (dot z (fun i => A i.val j) - t) 0) ≤
          (∑ a, max (dot z (fun i => A i.val (sample a)) - t) 0) /
            (Fintype.card K : ℝ) + ρ) (u : J → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ D * p j) :
    ∃ w : K → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = ∑ j, u j ∧
      ∀ v, |(∑ j, u j * A v j) - ∑ a, w a * A v (sample a)| ≤ D * ρ := by
  classical
  let m := ∑ j, u j
  let P : Set (K → ℝ) := Set.Icc (fun _ => 0) (fun _ => m) ∩ {w | ∑ a, w a = m}
  let E (v : V) : Set (K → ℝ) := {w |
    |(∑ j, u j * A v j) - ∑ a, w a * A v (sample a)| ≤ D * ρ}
  have compactP : IsCompact P := by
    apply isCompact_Icc.inter_right
    apply isClosed_eq _ continuous_const
    fun_prop
  have closedE (v : V) : IsClosed (E v) := by
    apply isClosed_le _ continuous_const
    fun_prop
  have meet (F : Finset V) : (P ∩ ⋂ v ∈ F, E v).Nonempty := by
    obtain ⟨w, hw, hm, err⟩ :=
      weights_of_hinge_event (fun (v : F) j => A v.val j) p sample D ρ hD hρ
        (fun i j => hA i.val j) (event F) u hu
    refine ⟨w, ⟨⟨hw, fun a => ?_⟩, hm⟩, ?_⟩
    · change w a ≤ m
      rw [←show (∑ j, w j) = m from hm]
      exact single_le_sum (fun b _ => hw b) (mem_univ a)
    · exact Set.mem_iInter₂.mpr (fun v hv => err ⟨v, hv⟩)
  obtain ⟨w, hwP, hwE⟩ := compactP.inter_iInter_nonempty E closedE meet
  have hall : ∀ v, w ∈ E v := Set.mem_iInter.mp hwE
  exact ⟨w, hwP.1.1, hwP.2, hall⟩

/-- Taking a signed absolutely convex mixture of opponents preserves each
shell's absolute-mass upper bound. -/
theorem signed_shell_mass {I L : Type*} [Fintype I] [Fintype L]
    (S : Finset L) (Y : I → L → ℝ) (nonneg : ∀ i l, 0 ≤ Y i l)
    (b : ℝ) (hb : 0 ≤ b) (mass : ∀ i, (∑ l ∈ S, Y i l) ≤ b)
    (z : I → ℝ) (hz : (∑ i, |z i|) ≤ 1) :
    (∑ l ∈ S, |∑ i, z i * Y i l|) ≤ b := by
  calc
    _ ≤ ∑ l ∈ S, ∑ i, |z i * Y i l| := sum_le_sum fun l _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, |z i| * (∑ l ∈ S, Y i l) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by rw [abs_mul, abs_of_nonneg (nonneg i l)]
    _ ≤ ∑ i, |z i| * b := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mass i) (abs_nonneg _)
    _ = (∑ i, |z i|) * b := (sum_mul ..).symm
    _ ≤ b := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz hb

#print axioms arbitrary_opponents_of_hinge
end Paper01.GapRad
