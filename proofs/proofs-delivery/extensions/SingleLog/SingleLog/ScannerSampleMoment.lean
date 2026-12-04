import SingleLog.ScannerSampleCounting
import SingleLog.HeldPairSum
import SingleLog.HeldSlots

/-! Second moments for the raw scanner's cumulative violation sets. The
opponent's sample, the board, and the full ballot tape are fixed before
the marginal average is taken. -/
namespace Paper01.SingleLog.ScannerSampleMoment
open Finset RectangleRun CumulativeScan ScannerSpecialists ScannerDeletion
open ScannerSampleCounting PrivateTape HeldSlots
open scoped BigOperators Classical
noncomputable section
variable {n T K H M m : ℕ}

theorem pair_moment (P : Setting n T K H M) (hn : 0<n) (hm : 0<m)
    (row : Bool) (other : Finset (Fin n)) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K≤M) :
    uniform (fun y : Fin m → Fin n =>
      ((learner P hn row other A t (support y)).card:ℝ)^2) * ((m:ℝ)+1)*(m+2) ≤
      2*(t*(K+1):ℝ)^2*n^2 := by
  let L := learner P hn row other A t
  let event (x : Fin (m+2) → Fin n) (p : Fin (m+2) × Fin (m+2)) :=
    doubleHit L p.1 p.2 x
  let p := uniform (fun y : Fin m → Fin n => ((L (support y)).card:ℝ)^2)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have bound (x : Fin (m+2) → Fin n) :
      ((univ : Finset (Fin (m+2))).offDiag.filter (event x)).card ≤ 2*(t*(K+1))^2 := by
    have cap := pair_count P hn row other A t hη horizon univ x
      (fun i _ j _ ne => HeldPairSum.rest_nonempty hm i j ne)
    have eq : ((univ : Finset (Fin (m+2))).offDiag.filter (event x)) =
        ((univ : Finset (Fin (m+2))) ×ˢ univ).filter (fun q => q.1 ≠ q.2 ∧
          x q.1 ∈ L (((univ.erase q.1).erase q.2).image x) ∧
          x q.2 ∈ L (((univ.erase q.1).erase q.2).image x)) := by
      ext q
      simp [event,doubleHit,mem_offDiag]
    rw [eq]
    exact cap
  have Hh := HeldPairSum.off_diagonal_average m event (2*(t*(K+1))^2) (p/(n:ℝ)^2)
    bound (fun i j hi => hit_mean L hn i j hi)
  have pos : (0:ℝ)<n^2 := by positivity
  have h := (mul_le_mul_of_nonneg_right Hh pos.le)
  push_cast at h
  have norm : p/(n:ℝ)^2*((m:ℝ)+1)*(m+2)*(n:ℝ)^2 = p*(m+1)*(m+2) := by
    field_simp
  rw [norm] at h
  exact h

/-- Plug in the actual sample count and use the manuscript's compression
parameter d. This hypothesis on t,K is purely integer arithmetic. -/
theorem marginal (P : Setting n T K H M) (hn : 0<n) (d : ℕ) (hd : 0<d)
    (row : Bool) (other : Finset (Fin n)) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K≤M) (compress : t*(K+1) ≤ d) :
    uniform (fun y : Fin (RectangleMean.seedSize n d) → Fin n =>
      ((learner P hn row other A t (support y)).card:ℝ)^2) ≤ 2*n*d := by
  let m := RectangleMean.seedSize n d
  have sq : Real.sqrt ((n:ℝ)*d) ≤ m := Nat.le_ceil _
  have hm : 0<m := by
    have hs : 0 < Real.sqrt ((n:ℝ)*d) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast hs.trans_le sq
  have h := pair_moment P hn (m:=m) hm row other A t hη horizon
  apply Area.violation_moment_bound (by exact_mod_cast hn) (by exact_mod_cast hd) m sq
  refine h.trans ?_
  have cp : (t:ℝ)*(K+1) ≤ d := by exact_mod_cast compress
  gcongr

theorem actual_marginals (P : Setting n T K H M) (hn : 0<n) (d : ℕ) (hd : 0<d)
    (hm : 0<RectangleMean.seedSize n d)
    (opponent : Fin (RectangleMean.seedSize n d) → Fin n) (A : Table n) (t : ℕ)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : t*K≤M) (compress : t*(K+1) ≤ d) :
    uniform (fun y => ((P.state ⟨_,hm,y,opponent⟩ A t).rowViol.card:ℝ)^2) ≤ 2*n*d ∧
      uniform (fun y => ((P.state ⟨_,hm,opponent,y⟩ A t).colViol.card:ℝ)^2) ≤ 2*n*d := by
  have r := marginal P hn d hd true (support opponent) A t hη horizon compress
  have c := marginal P hn d hd false (support opponent) A t hη horizon compress
  have eqR (y : Fin (RectangleMean.seedSize n d) → Fin n) :
      learner P hn true (support opponent) A t (support y) = (P.state ⟨_,hm,y,opponent⟩ A t).rowViol :=
    learner_actual P hn true ⟨_,hm,y,opponent⟩ A t
  have eqC (y : Fin (RectangleMean.seedSize n d) → Fin n) :
      learner P hn false (support opponent) A t (support y) = (P.state ⟨_,hm,opponent,y⟩ A t).colViol :=
    learner_actual P hn false ⟨_,hm,opponent,y⟩ A t
  simpa only [eqR,eqC] using And.intro r c

#print axioms marginal
#print axioms actual_marginals
end
end Paper01.SingleLog.ScannerSampleMoment
