import GapEndUniformMany

/-! Measurability of adaptive private tapes requires no accuracy promise
or probability estimate. The gate is clipped to the unit interval in
the actual sampler, even outside the parameter range of its mass formula. -/
namespace Paper01.GapEndHistoryMeas
open MeasureTheory GapEnd GapEndUniform TightPool GapEndSelect
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem bind_event {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (p : Ω → I) (E : I → Ω → Prop)
    (hp : ∀ i, MeasurableSet {u | p u = i}) (hE : ∀ i, MeasurableSet {u | E i u}) :
    MeasurableSet {u | E (p u) u} := by
  have cover : {u | E (p u) u} = ⋃ i, {u | p u = i} ∩ {u | E i u} := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  rw [cover]
  exact MeasurableSet.iUnion fun i => (hp i).inter (hE i)

theorem phase (A : Board n) (t : ℝ) (anchor : Hist n) (T m b : ℕ) (hp : Hist n) (E : Hist n → Prop) :
    MeasurableSet {u | E (runDraw A t anchor T m b hp u)} := by
  induction b generalizing hp with
  | zero => by_cases h : E hp <;> simp [runDraw,h]
  | succ b ih =>
    change MeasurableSet {u : Fin (b+1) → Raw | E (runDraw A t anchor T m b
      (stopAdvance anchor T m hp (propose A t anchor hp (u 0))) (fun j => u j.succ))}
    apply bind_event (fun u : Fin (b+1) → Raw => propose A t anchor hp (u 0))
      (fun o u => E (runDraw A t anchor T m b (stopAdvance anchor T m hp o) (fun j => u j.succ)))
    · intro o
      let head := fun z : Fin (b+1) → Raw => z 0
      have meas : Measurable head := measurable_pi_apply _
      exact @meas {w | propose A t anchor hp w = o}
        (atom (rowDist t (rowScore A anchor)) (fun i => gate t (rowScore A hp i))
          (colDist t (colScore A (hp++anchor))) o).1
    · intro o
      let tail := fun z : Fin (b+1) → Raw => fun j : Fin b => z j.succ
      have meas : Measurable tail := measurable_pi_lambda _ (fun j : Fin b => measurable_pi_apply j.succ)
      exact @meas {w | E (runDraw A t anchor T m b (stopAdvance anchor T m hp o) w)} (ih _)

#print axioms phase

theorem many (A : Board n) (t : ℝ) (T m B H : ℕ) (g : Hist n)
    (E : Hist n → Prop) : MeasurableSet {z | E (manyDraw A t T m B H g z)} := by
  induction H generalizing g with
  | zero => by_cases h : E g <;> simp [manyDraw,h]
  | succ H ih =>
    change MeasurableSet {z : Fin (H+1) → Fin B → Raw |
      E (manyDraw A t T m B H (runDraw A t g T m B [] (z 0) ++ g) (fun j => z j.succ))}
    apply bind_event (fun z : Fin (H+1) → Fin B → Raw => runDraw A t g T m B [] (z 0))
      (fun hp z => E (manyDraw A t T m B H (hp++g) (fun j => z j.succ)))
    · intro hp
      let head := fun z : Fin (H+1) → Fin B → Raw => z 0
      have meas : Measurable head := measurable_pi_apply _
      exact @meas {w | runDraw A t g T m B [] w = hp} (phase A t g T m B [] (· = hp))
    · intro hp
      let tail := fun z : Fin (H+1) → Fin B → Raw => fun j : Fin H => z j.succ
      have meas : Measurable tail := measurable_pi_lambda _ (fun j : Fin H => measurable_pi_apply j.succ)
      exact @meas {w | E (manyDraw A t T m B H (hp++g) w)} (ih _)

#print axioms many
end
end Paper01.GapEndHistoryMeas
