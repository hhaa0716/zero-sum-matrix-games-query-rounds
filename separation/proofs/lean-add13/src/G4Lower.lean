import G4Confidence
import G4Exact
import G4ExactScale
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
open Real Filter
open scoped Classical
noncomputable section
variable {n b : ℕ} [NeZero n] {s ρ : ℝ}

/-- It suffices for the lower bounds to use one common sign per round.
    Conditional on the public history and both actions its mean is fixed. -/
def reaches (n : ℕ) [NeZero n] (s ρ : ℝ) (b : ℕ) :=
  ∃ alg : Strategy n, ∀ M : Loss n, (∀ i j, |M i j| ≤ 1) →
    1-ρ ≤ scoreSign alg M s b []

def affine (M : Loss n) : Loss n := fun i j => 1 + 2*M i j

omit [NeZero n] in
theorem affine_avg (p : Mix (Fin n)) (f : Fin n → ℝ) :
    E p.val (fun i => 1+2*f i) = 1 + 2*E p.val f := by
  unfold E
  simp only [mul_add,mul_one,sum_add_distrib,p.property.2]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem double_gap (M : Loss n) (p : Actions n) :
    2*gap M p ≤ gap (affine M) p := by
  let C := fun j => E p.1.val (fun i => M i j)
  let R := fun i => E p.2.val (M i)
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_sup' univ_nonempty C
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_inf' univ_nonempty R
  change 2*(univ.sup' univ_nonempty C - univ.inf' univ_nonempty R) ≤ _
  rw [ej,ei]
  refine le_trans ?_ (sub_le_sub
    (le_sup' (fun k => E p.1.val (fun a => affine M a k)) hj)
    (inf'_le (fun k => E p.2.val (affine M k)) hi))
  unfold affine R C
  rw [affine_avg,affine_avg]
  exact le_of_eq (by ring)

def recode (h : Past n) : Past n := h.map fun a => (a.1,1 + 2*a.2)
def signs (A : MatrixInput n) := affine (lossInput A)

omit [NeZero n] in
theorem extremes (A : MatrixInput n) (ha : Allowed .binary A) (i j) :
    signs A i j = 1 ∨ signs A i j = -1 := by
  change NearModel.Binary A at ha
  rcases ha i j with hj|hj <;> norm_num [signs,affine,lossInput,hj]

theorem sign_transfer (A : MatrixInput n) (ha : Allowed .binary A) (alg : Strategy n)
    (hs : 0 < s) (b : ℕ) (h : Past n) :
    scoreSign alg (signs A) s b (recode h) ≤
    score (alg ∘ recode) (lossInput A) s b h := by
  induction b generalizing h with
  | zero =>
    rw [scoreSign,score]
    by_cases yes : gap (signs A) (alg (recode h)) ≤ s
    · have ok : gap (lossInput A) ((alg ∘ recode) h) ≤ s := by
        change gap (lossInput A) (alg (recode h)) ≤ s
        unfold signs at yes
        linarith [double_gap (lossInput A) (alg (recode h))]
      rw [if_pos yes,if_pos ok]
    rw [if_neg yes]; split <;> norm_num
  | succ b ih =>
    rw [scoreSign,score]
    apply E_mono (move_ok (alg (recode h)))
    intro c
    have step := ih ((c,lossInput A c.1 c.2)::h)
    change scoreSign alg (signs A) s b ((c,signs A c.1 c.2)::recode h) ≤ _ at step
    rcases extremes A ha c.1 c.2 with eq|eq <;> rw [eq] at step ⊢ <;>
      norm_num <;> exact step

theorem sign_exact (r : reaches n s ρ b) (hs : 0 < s) (hr : ρ ≤ 1/3) :
    ∃ alg : Strategy n, ∀ A : MatrixInput n, Allowed .binary A →
      2/3 ≤ score alg (lossInput A) s b [] := by
  obtain ⟨alg,g⟩ := r
  refine ⟨alg ∘ recode,fun A ha => le_trans (by linarith : (2:ℝ)/3 ≤ 1-ρ)
    ((g (signs A) ?_).trans (sign_transfer A ha alg hs b []))⟩
  intro i j
  rcases extremes A ha i j with h|h <;> simp [h]

theorem sign_conf (hn : 100 ≤ n) (hs : 0<s) (hu : s<1/2)
    (hp : 0<ρ) (hr : ρ≤1/3) (r : reaches n s ρ b) :
    (n:ℝ)/s^2 * log (1/ρ) ≤ 15*b := by
  obtain ⟨alg,g⟩ := r
  refine confidence hn alg b hs hu hp hr (fun i => g _ (fun j k => ?_))
  have h := alt_range i j k hs hu
  exact abs_le.mpr ⟨h.1.le,h.2.le⟩

def target (n : ℕ) (s ρ : ℝ) :=
  (n:ℝ)/s^2 * (min (log n) (log (1+log n/s^2)) + log (1/ρ))

/-- All precisions, with the finite-table factor in the first summand. -/
theorem direct_lower {s0 : ℝ} (h0 : 0<s0) (h1 : s0<1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (s ρ : ℝ) (b : ℕ),
    0 < s → s ≤ s0 → 0 < ρ → ρ ≤ 1/3 → reaches n s ρ b →
    c * (n*Thin.paperF n s + (n:ℝ)/s^2*log (1/ρ)) ≤ (b:ℝ) := by
  obtain ⟨c,hc,v⟩ := exact_lower h0 h1
  refine ⟨1/(1/c+15),by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop (100:ℕ)] with k f hn
  intro un a δ t ha hs' hd hu r
  obtain ⟨alg,win⟩ := sign_exact r ha hu
  have aa := f a t alg ha hs' win
  have bb := sign_conf hn ha (hs'.trans_lt h1) hd hu r
  have h : k * Thin.paperF k a ≤ (t:ℝ)/c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ)<1/c+15)]
  linarith only [bb,h, show (t:ℝ)/c = (1/c)*t by ring]

#print axioms direct_lower
end
end Review.Manuscript.Observed
