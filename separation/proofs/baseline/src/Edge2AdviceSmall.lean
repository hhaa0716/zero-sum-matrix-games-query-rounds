import Edge2AdviceStatic
import Edge2AdviceFit
import E3Advice

namespace Edge2.Advice
open MeasureTheory
noncomputable section
universe u

/-- The public partition and first K rows are fixed before the hard input.
No correctness, integrability or stopping requirement outside the promise. -/
theorem small {N n H K : ℕ} {x a Q : ℝ} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0<K) (h : K≤n) (he : K=2*H) (hn : 4*K*N ≤ n)
    (hN : (10:ℝ)^20 ≤ Real.log N) (ha : 0<a) (ha' : a≤1/48) (hx : 8*(H:ℝ)*x≤a)
    (num : RangeProof.Strong N a) (alg : Solver (standard hK h) μ x Q) :
    (1/3686400)*RangeProof.F N a ≤ Q := by
  obtain ⟨m,d,k,l,p,u,ε,hm,hsz,hd,hk,hu,hp,he',small,hl,scale,hm4,hks,hpk,numeric,loss⟩ := num
  have pos : 0 < N := by omega
  obtain ⟨r,M,t,hr,hr',ht,lim,stat⟩ := geometry pos hN hm4 ha ha' hk hks hp hpk
  have hard := hardFine hm hd ha ha' hu hp he' small hl scale numeric stat
  have le := fineEnd hK h he hn pos hm hsz hr hr' ha ha' hx ht lim hard alg
  linarith only [le,loss]
#print axioms small
end
end Edge2.Advice