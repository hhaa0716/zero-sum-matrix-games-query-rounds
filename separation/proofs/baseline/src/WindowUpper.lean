import Certified

namespace Unified
open Paper01 BinaryReduction MeasureTheory WholeWindow Filter FirstReadNormalForm
open Paper01.Adaptive Paper01.PathCollision Paper01.ValueQueryModel
open scoped Topology Classical
noncomputable section

theorem card_le {C E : Type} [DecidableEq C] (tr : Transcript C E) :
    (addresses tr).card ≤ queryCount tr := by
  induction tr with
  | nil => simp [addresses,queryCount]
  | cons b tr ih =>
    simp only [addresses, queryCount]
    apply (Finset.card_union_le _ _).trans
    rw [Nat.add_comm b.length]
    exact Nat.add_le_add ih ((List.toFinset_card_le _).trans (by simp))

variable {D : InputClass} {t : WholeWindow.Task} {s a : ℝ} {R : ℕ}

theorem scanner (D : InputClass) (t : WholeWindow.Task) {q : ℕ → ℝ}
    (h : ∀ n : ℕ, ∀ [NeZero n], Paper01.SingleLog.ScannerMain.HasJointAlgorithm n s R (q n)) :
    PathSolves D t s R q := by
  intro n hn
  obtain ⟨Ω,fin,inh,ask,report,cert⟩ := ScannerWholeBridge.at_dimension (h n)
  let : Fintype Ω := fin
  let : Nonempty Ω := inh
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  refine ⟨Ω,⊤,μ,inferInstance,ask,fun w tr => ScannerWholeBridge.project (report w tr) t,
    fun _ _ _ => trivial,fun _ _ => trivial,?_⟩
  intro A hA
  obtain ⟨hard,all⟩ := cert D A hA
  refine ⟨measurable_of_finite _,?_,(all t).mwin,(all t).win⟩
  intro w
  exact (Nat.cast_le.mpr (card_le (observe ask R A w))).trans (hard w).2

theorem standard (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1) :
    PathLog D t s (2*⌈1/s⌉₊+3) := by
  refine ⟨fun n : ℕ => 426240*n*Real.log (2*(n:ℝ))/s^4,
    ⟨426240/s^4, by positivity, Eventually.of_forall fun n => le_of_eq (by ring)⟩, ?_⟩
  exact scanner D t (fun n _ => Paper01.SingleLog.ScannerMain.window n hs hs1.le)

def cap (s : ℝ) := 2 * depth s + if 1/s = (⌈1/s⌉₊:ℝ) then 5 else 3

theorem sharp (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1) :
    PathLog D t s (cap s) := by
  have hc := (ceil_data hs hs1).2.2
  unfold cap
  split
  · rw [show 2 * depth s + 5 = 2*⌈1/s⌉₊+3 by omega]
    exact standard D t hs hs1
  · rename_i ne
    let γ := s * (⌈1/s⌉₊:ℝ) - 1
    have hg : 0 < γ := sub_pos.mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hs).mp (lt_of_le_of_ne (Nat.le_ceil _) ne))
    have hround : ⌈(1+γ)/s⌉₊ = ⌈1/s⌉₊ := by
      rw [show (1+γ)/s=(⌈1/s⌉₊:ℝ) by apply (div_eq_iff hs.ne').mpr; unfold γ;ring,
        Nat.ceil_natCast]
    rw [show 2*depth s + 3 = 2*⌈(1+γ)/s⌉₊+1 by omega]
    refine ⟨fun n : ℕ => 426240*n*Real.log (2*(n:ℝ))/((min γ 1)^2*s^2),
      ⟨426240/((min γ 1)^2*s^2),by positivity,Eventually.of_forall fun n => le_of_eq (by ring)⟩,?_⟩
    exact scanner D t (fun n _ =>
      Paper01.SingleLog.ScannerMain.classical_all_margins n hs hs1.le hg)

theorem SingleLog.weaken (ha : 0 ≤ a) (h : SingleLog D t s R) : Feasible D t a s R := by
  obtain ⟨q,budget,run⟩ := h
  refine ⟨q,?_,run⟩
  intro δ hδ
  obtain ⟨N,hN⟩ := TightWholeWindow.nearlinear budget δ hδ
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h1
  exact (hN n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith))

theorem PathLog.weaken (ha : 0 ≤ a) (h : PathLog D t s R) : PathFeasible D t a s R := by
  obtain ⟨q,budget,run⟩ := h
  refine ⟨q,?_,run⟩
  intro δ hδ
  obtain ⟨N,hN⟩ := TightWholeWindow.nearlinear budget δ hδ
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h1
  exact (hN n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith))

def best (D : InputClass) (t : WholeWindow.Task) (a s : ℝ) :=
  sInf {R | Feasible D t a s R}

def logBest (D : InputClass) (t : WholeWindow.Task) (s : ℝ) :=
  sInf {R | SingleLog D t s R}

theorem least (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) :
    IsLeast {R | Feasible D t a s R} (best D t a s) :=
  ⟨Nat.sInf_mem ⟨_, (sharp D t hs hs1).forget.weaken ha⟩, fun _ h => Nat.sInf_le h⟩

theorem logLeast (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1) :
    IsLeast {R | SingleLog D t s R} (logBest D t s) :=
  ⟨Nat.sInf_mem ⟨_, (sharp D t hs hs1).forget⟩, fun _ h => Nat.sInf_le h⟩

theorem window (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hthin : a < 1/(depth s:ℝ)) :
    2 * depth s ≤ best D t a s ∧ best D t a s ≤ logBest D t s ∧ logBest D t s ≤ cap s := by
  have smallLeast := logLeast D t hs hs1
  have bigLeast := least D t hs hs1 ha
  exact ⟨lower hs hs1 hthin bigLeast.1,bigLeast.2 (SingleLog.weaken ha smallLeast.1),
    smallLeast.2 (sharp D t hs hs1).forget⟩

theorem interval (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hthin : a < 1/(depth s:ℝ)) :
    2*⌈1/s⌉₊-2 ≤ best D t a s ∧ best D t a s ≤ 2*⌈1/s⌉₊+3 := by
  obtain ⟨lo,h,hi⟩ := window D t hs hs1 ha hthin
  have hc := (ceil_data hs hs1).2.2
  unfold cap at hi
  split at hi <;> omega

theorem scaled (D : InputClass) (t : WholeWindow.Task) (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hthin : a < 1/(depth s:ℝ)) :
    2 - 2*s ≤ s * best D t a s ∧ s * best D t a s ≤ 2 + 5*s := by
  obtain ⟨lo,hi⟩ := interval D t hs hs1 ha hthin
  exact WindowLimit.scaled_bounds s hs _ lo hi

theorem coefficient (D : InputClass) (t : WholeWindow.Task) (f : ℝ → ℝ)
    (h : ∀ s : ℝ, 0 < s → s < 1/4 → 0 ≤ f s ∧ f s < 1/(depth s:ℝ)) :
    Tendsto (fun s : ℝ => s * (best D t (f s) s : ℝ)) (𝓝[>] 0) (𝓝 2) := by
  apply WindowLimit.coefficient_two (fun s => best D t (f s) s)
  intro x hx hx4
  exact interval D t hx (by linarith) (h x hx hx4).1 (h x hx hx4).2

#print axioms window
#print axioms scaled
#print axioms coefficient
end
end Unified

