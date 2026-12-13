import VSepMeasure
import VSepClip
import VSepEntropy
import VSepScale

namespace Matched.Center
open Finset Real Posterior
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] {s r θ : ℝ}

/-- On the weak instance, clipping only the marked columns produces a rare
event by a multiset net.  A conditional entropy inequality transfers that
event back, with all squared errors averaged under the original bias law. -/
theorem sepWeak (b : ι → ℝ) (ν : Law ι) (H : Scale θ r) (hb : ∀ i, |b i| ≤ r/2)
    (hs : 0<s) (hs1 : s ≤ 1) (hr : 16*s ≤ r) (wide : 10^16 ≤ (n:ℝ)*s^2)
    (mark : 1000000*log (2+n*s^2) ≤ (n:ℝ)*θ*s^2)
    (tail : ν.E (fun i => (max (b i+8*s) 0)^2) ≤ 4*s^2/(n*s^2)^4) :
    (sepBoard n b ν θ).E (fun A => flag (1/2-3*s < value A)) ≤ 1/100 := by
  have big := sepWide wide
  obtain ⟨l,hl,hscale,err⟩ := multisetTilt hs hs1 rfl big mark
  apply coarseTilt (θ:=θ) hs hs1 wide (by linarith only [big,mark])
  apply sepTiltMix H b ν _ tail
  intro z
  refine (sepTiltRow (l:=l) H (b ∘ z) s _ ?_).trans (add_le_add le_rfl err)
  intro a
  let u := b ∘ z
  have hu (i) : |u i| ≤ r := (hb (z i)).trans (by linarith [H.radius])
  have h := clipBounds H u a hu hr hs
  have e := tiltTransfer (probBit θ u a) (clipped θ s u a) (fun c => (h c).1)
    (fun c => (h c).2.1) (fun A => 1/2-3*s < value A) (n*θ/512)
  simp only [fun c => (h c).2.2] at e
  exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (clipFixed H u a hu hr hl hs hscale) (exp_pos _).le))

#print axioms sepWeak
#print axioms sepStrong
end
end Matched.Center
