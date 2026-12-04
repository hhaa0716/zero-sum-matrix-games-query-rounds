import DegreeOneSelection
import DegreeOneSaddle
import IntervalSolver

/-! Once the baseline has been recovered, a single set of queries and a
single output per answer transcript work simultaneously for all promised
input completions. The output gives both security bounds and a saddle gap. -/

namespace Paper01.Upper.DegreeOne

open Finset
open VirtualRow

def Guarantee {n : ℕ} (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (w s : ℝ) (M : ℕ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
  (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
  (∀ j, w - 2/(M:ℝ) ≤ ∑ i, x i * A i j) ∧
  (∀ i, (∑ j, y j * A i j) ≤ w + 2/(M:ℝ)) ∧
  ∀ i j, (∑ j', y j' * A i j') - (∑ i', x i' * A i' j) ≤ s

/-- The common output specification for the upper bounds: the very same
distributions have full gap at most s, and the estimate w is within 2/M
of the actual maximin value. -/
theorem Guarantee.spec {n : ℕ} [Nonempty (Fin n)] {A : Fin n → Fin n → ℝ}
    {x y : Fin n → ℝ} {w s : ℝ} {M : ℕ} (h : Guarantee A x y w s M) :
    ∃ X Y : IntervalSolver.Mix (Fin n), X.val = x ∧ Y.val = y ∧
      IntervalSolver.fullGap A X Y ≤ s ∧ |w - IntervalSolver.gameValue A| ≤ 2/(M:ℝ) := by
  obtain ⟨hx,hsx,hy,hsy,hl,hu,hgap⟩ := h
  let X : IntervalSolver.Mix (Fin n) := ⟨x,hx,hsx⟩
  let Y : IntervalSolver.Mix (Fin n) := ⟨y,hy,hsy⟩
  have hlow : IntervalSolver.lower A X (w - 2/(M:ℝ)) := hl
  have hupp : IntervalSolver.upper A Y (w + 2/(M:ℝ)) := hu
  have hv := IntervalSolver.bounds_value hlow hupp
  refine ⟨X,Y,rfl,rfl,?_,abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩⟩
  unfold IntervalSolver.fullGap
  rw [sub_le_iff_le_add]
  apply sup'_le
  intro i _
  have hh : IntervalSolver.mean Y (A i) - s ≤
      univ.inf' univ_nonempty (fun j => IntervalSolver.mean X (fun k => A k j)) := by
    apply le_inf'
    intro j _
    change (∑ j', y j' * A i j') - s ≤ ∑ i', x i' * A i' j
    linarith [hgap i j]
  linarith

private def restore {n : ℕ} {b c : Fin n → ℝ} {t q w : ℝ} {E F : Fin n → Fin n → ℝ}
    (hr : ∀ i, KeepRow (fun k => t < b k) (fun l => c l < q) E i ↔
               KeepRow (fun k => t < b k) (fun l => c l < q) F i)
    (hc : ∀ j, KeepCol (fun k => t < b k) (fun l => c l < q) E j ↔
               KeepCol (fun k => t < b k) (fun l => c l < q) F j)
    (heq : ∀ i j, KeepRow (fun k => t < b k) (fun l => c l < q) E i ∨
                  KeepCol (fun k => t < b k) (fun l => c l < q) E j → E i j = F i j)
    (C : CoreCertificate b c F t q w) : CoreCertificate b c E t q w where
  x := { C.x with outside := fun i hi => C.x.outside i (fun hf => hi ((hr i).mpr hf)) }
  y := { C.y with outside := fun j hj => C.y.outside j (fun hf => hj ((hc j).mpr hf)) }
  xInside := by
    intro j hj
    simpa only [fun i => heq i j (Or.inr hj)] using C.xInside j ((hc j).mp hj)
  xVirtual := C.xVirtual
  yInside := by
    intro i hi
    simpa only [fun j => heq i j (Or.inl hi)] using C.yInside i ((hr i).mp hi)
  yVirtual := C.yVirtual

theorem second_round {n : ℕ} (b c : Fin n → ℝ) (s : ℝ) (M : ℕ) (hs : 0<s)
    (hM : 0<M) (hN : M≤n) (hmass : 4/s ≤ (M:ℝ)) :
    ∃ Q : Finset (Fin n × Fin n), Q.card ≤ 2*M*n ∧
      ∀ B : Fin n → Fin n → ℝ, ∃ (x y : Fin n → ℝ) (w : ℝ),
      ∀ (A E : Fin n → Fin n → ℝ),
        (∀ i j, (i,j) ∈ Q → A i j = B i j) →
        (∀ i j, A i j = b i + c j + E i j) →
        (∀ i j, -2 ≤ E i j ∧ E i j ≤ 2) →
        SparseRows E → SparseCols E → Guarantee A x y w s M := by
  classical
  have hNc : M ≤ Fintype.card (Fin n) := by simpa using hN
  obtain ⟨S,t,hS,htop,hi⟩ := top_selection b M hM hNc
  obtain ⟨D,q,hD,hbottom,lo⟩ := bottom_selection c M hM hNc
  refine ⟨secondBatch b c t q, ?_, ?_⟩
  · have h := secondBatch_cost b c t q S D hi lo
    simp only [Fintype.card_fin, hS, hD] at h
    exact h.trans (by ring_nf; rfl)
  intro B
  let F := observed b c t q B
  obtain ⟨w, ⟨C⟩⟩ := exists_coreCertificate b c F t q
  refine ⟨redistribute S C.x.real C.x.virtual, redistribute D C.y.real C.y.virtual, w, ?_⟩
  intro A E reads entries bound rs cs
  have hag : observed b c t q A = F := observed_ext b c t q A B reads
  obtain ⟨hr,hc,heq⟩ := observed_core b c t q E A entries rs cs
  rw [hag] at hr hc heq
  let C' := restore hr hc heq C
  obtain ⟨x,y,hx,hy,h⟩ := lift_core b c E A t q w 2 s entries bound (by norm_num) hs rs cs
    S D (card_pos.mp (hS ▸ hM)) (hD.trans hS.symm) (by norm_num [hS]; exact hmass)
    htop hbottom C'
  subst x; subst y
  simpa only [Guarantee, hS, C', restore] using h

#print axioms second_round

end Paper01.Upper.DegreeOne
