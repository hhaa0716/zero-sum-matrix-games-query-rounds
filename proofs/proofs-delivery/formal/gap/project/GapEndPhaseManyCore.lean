import GapEndManyBound
import GapEndPhaseRun

namespace Paper01.GapEndPhaseMany
noncomputable section
open GapEnd GapEndPhaseRun
variable {n : ℕ} [NeZero n]

def kernel (A : Board n) (t : ℝ) (T m B : ℕ) (f : Hist n → ℝ) (h : Hist n) : ℝ :=
  phaseMean A t h T m (fun hp => f (hp++h)) B []

def many (A : Board n) (t : ℝ) (T m B H : ℕ) (f : Hist n → ℝ) (h : Hist n) : ℝ :=
  GapEndManyBound.many (kernel A t T m B) H f h

omit [NeZero n] in
@[simp] theorem many_zero (A : Board n) (t : ℝ) (T m B : ℕ)
    (f : Hist n → ℝ) (h : Hist n) : many A t T m B 0 f h = f h := rfl

omit [NeZero n] in
theorem many_succ (A : Board n) (t : ℝ) (T m B H : ℕ)
    (f : Hist n → ℝ) (h : Hist n) :
    many A t T m B (H+1) f h =
    phaseMean A t h T m (fun hp => many A t T m B H f (hp++h)) B [] := rfl

theorem kernel_mono (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (T m B : ℕ) (f g : Hist n → ℝ)
    (hfg : ∀ h, f h ≤ g h) (h : Hist n) :
    kernel A t T m B f h ≤ kernel A t T m B g h :=
  phase_mono A t h T m ht ht' hA (fun hp => hfg (hp++h)) B []

theorem kernel_const (A : Board n) (t : ℝ) (T m B : ℕ)
    (c : ℝ) (h : Hist n) : kernel A t T m B (fun _ => c) h = c :=
  phase_const A t h T m c B []

theorem kernel_shift (A : Board n) (t : ℝ) (T m B : ℕ)
    (c : ℝ) (f : Hist n → ℝ) (h : Hist n) :
    kernel A t T m B (fun g => f g+c) h = kernel A t T m B f h + c := by
  unfold kernel
  rw [phase_add A t h T m (fun hp => f (hp++h)) (fun _ => c),
    phase_const]

theorem many_mono (A : Board n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hA : ∀ i j, 0 ≤ A i j) (T m B H : ℕ) (f g : Hist n → ℝ)
    (hfg : ∀ h, f h ≤ g h) (h : Hist n) :
    many A t T m B H f h ≤ many A t T m B H g h :=
  GapEndManyBound.monotone _ (kernel_mono _ ht ht' hA _ _ _) H f g hfg h

end
end Paper01.GapEndPhaseMany
