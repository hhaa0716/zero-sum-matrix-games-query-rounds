import V2Game
namespace Matched
open Real Finset
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
def Law.mix (p : Law α) (q : α → Law β) : Law β where
  wt b := ∑ a, p.wt a * (q a).wt b
  nn b := sum_nonneg fun a _ => mul_nonneg (p.nn a) ((q a).nn b)
  norm := by rw [sum_comm];simp only [← mul_sum,Law.norm,mul_one]

theorem Law.average (p : Law α) (q : α → Law β) (f : β → ℝ) :
    (p.mix q).E f = p.E (fun a => (q a).E f) := by
  simp only [E,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable {n L : ℕ} {B s ε θ : ℝ}
def lawOnBoards (n : ℕ) (P : Pair L s B ε) (ν : Law (Idx L)) (θ : ℝ) : Law (Board n) :=
  (Law.joint (fun _ : Fin n => ν)).mix fun z =>
    (marks n θ).mix (bits (P.b ∘ z))

theorem onBoards (P : Pair L s B ε) (ν : Law (Idx L)) (θ : ℝ) (f : Board n → ℝ) :
    (lawOnBoards n P ν θ).E f = experiment P ν θ f := by
  simp only [lawOnBoards,experiment,pay,Law.average]

theorem supported (P : Pair L s B ε) {z : Fin n → Idx L}
    (hz : 0 < (Law.joint (fun _ : Fin n => P.weak)).wt z) (i : Fin n) : z i ≠ none := by
  intro he
  change 0 < ∏ j, P.p (z j) at hz
  rw [prod_eq_zero (mem_univ i) (by rw [he,P.absent])] at hz
  exact lt_irrefl _ hz

theorem weakProb [NeZero n] (P : Pair L s B ε) (hs : 0 < s) (hs1 : s ≤ 1)
    (hB : B*s ≤ 1) (hθ : 0 < θ) (hθ1 : θ < 1) :
    (lawOnBoards n P P.weak θ).E (fun A => flag (1/2-3*s < value A)) ≤
      n*exp (-(n*θ*s^2/16)) := by
  rw [onBoards,experiment]
  let p := Law.joint (fun _ : Fin n => P.weak)
  apply le_trans _ (p.const _).le
  apply Law.mono_on
  intro z hz
  have bound (i : Fin n) : -1 ≤ (P.b ∘ z) i ∧ (P.b ∘ z) i ≤ -8*s := by
    refine ⟨le_trans (by linarith : -1 ≤ -(B*s)) (P.lo _),?_⟩
    have ne := supported P hz i
    change P.b (z i) ≤ _
    cases h : z i with
    | none => contradiction
    | some a => exact P.hi a
  have hmark : θ ≤ (coin θ).E (fun b => flag (b = true)) := by
    rw [coin_e hθ.le hθ1.le];simp [flag]
  unfold pay
  refine ((marks n θ).mono (fun a => weakFixed _ a hs hs1 bound)).trans ?_
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left
    (random_support (coin θ) (fun b => b = true) hs hs1 hmark) (Nat.cast_nonneg _)

theorem strongProb [NeZero n] (P : Pair L s B ε) (hs : 0 < s) (hs1 : s ≤ 1/2) (θ : ℝ) :
    (lawOnBoards n P P.strong θ).E (fun A => flag (value A < 1/2-s)) ≤
      n*exp (-(n*ε*s^2/16)) := by
  rw [onBoards,experiment]
  let p := Law.joint (fun _ : Fin n => P.strong)
  have hmark : ε ≤ P.strong.E (fun j => flag (j = none)) := by
    simpa [Law.E,Pair.strong,flag] using P.heavy
  have hp (z : Fin n → Idx L) :
      pay θ (P.b ∘ z) (fun A => flag (value A < 1/2-s)) ≤
      n*∏ i, tilt s (z i = none) :=
    ((marks n θ).mono (fun a => strongFixed P z a hs hs1)).trans ((marks n θ).const _).le
  refine (p.mono hp).trans ?_
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left (random_support P.strong (fun j => j = none) hs
    (by linarith) hmark) (Nat.cast_nonneg _)

theorem smallTail {n : ℕ} (hn : 1 ≤ (n:ℝ)) {ρ : ℝ} (h : 48*log n ≤ n*ρ*s^2) :
    n*exp (-(n*ρ*s^2/16)) ≤ 1/(n:ℝ)^2 := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 : exp (-(n*ρ*s^2/16)) ≤ 1/(n:ℝ)^3 := by
    apply le_trans _ (exp_log (show 0 < 1/(n:ℝ)^3 by positivity)).le
    rw [log_div one_ne_zero (by positivity : (n:ℝ)^3 ≠ 0),log_one,log_pow,exp_le_exp]
    push_cast;linarith
  exact (mul_le_mul_of_nonneg_left h1 hn0.le).trans_eq (by field_simp)

#print axioms weakProb
#print axioms strongProb
#print axioms smallTail
end
end Matched

