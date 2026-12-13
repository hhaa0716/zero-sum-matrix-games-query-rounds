import J5Test
import V2Distribution
namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

open scoped Classical
variable {L N : ℕ} {s B ε : ℝ} {t : DT n}

def origin (n : ℕ) : Node n := ⟨1,fun _ => 1,fun _ => 1,fun _ => 0⟩
theorem init (n : ℕ) (i : Fin n) : (origin n).Ready i ∅ :=
  ⟨one_pos,fun _ => one_pos,fun _ => one_pos,fun _ => by change |(0:ℝ)| ≤ 1;simp,fun _ _ => rfl⟩

theorem start (n N : ℕ) (θ r x : ℝ) :
    (origin n).cap θ r x N = exp (64*r^4*n*θ^2 + 1024*r^4*N*θ) := by
  have e (j : Fin n) : (origin n).term θ x j = 1 := by
    simp [Node.term,origin,Node.y,Node.z]
  have w : (origin n).w θ x = fun _ => θ := by
    funext j
    rw [Node.w,e]
    simp [Node.y,origin]
  unfold Node.cap Node.mass Node.cost
  simp only [e,prod_const_one,mul_one,w,Posterior.initial]
  change 1 * _ = _
  rw [one_mul];congr 1;ring

theorem root (θ : ℝ) (i : Fin n) (v : Row n) (x : ℝ) (t : DT n) :
    (origin n).test θ i v t x = pay θ (Function.update v i x) (eval t) := by
  simp [Node.test,Node.raw,origin,Node.y,Node.z,pay]

theorem one (P : Pair L s B ε) (ok : Ok ∅ N t) (i : Fin n) (v : Row n)
    (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1/8) (radius : r = 2*B*s)
    (hv : ∀ j, |v j| ≤ r) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (scale : exp (64*r^4*n*θ^2 + 1024*r^4*N*θ) ≤ n) :
    |P.weak.E (fun k => pay θ (Function.update v i (P.b k)) (eval t)) -
     P.strong.E (fun k => pay θ (Function.update v i (P.b k)) (eval t))| ≤
      4*n*(1/2:ℝ)^L := by

  have z := Node.estimate ok (init n i) ⟨hθ,hθ1,hr,hr'⟩ hv P hs radius
  unfold Node.mix at z
  simp only [root,start] at z
  exact z.trans ((mul_le_mul_of_nonneg_left (add_le_add scale scale)
    (by positivity : 0 ≤ 2*(1/2:ℝ)^L)).trans_eq (by ring))

def experiment (P : Pair L s B ε) (priorLaw : Law (Idx L)) (θ : ℝ) (f : Board n → ℝ) :=
  (Law.joint (fun _ : Fin n => priorLaw)).E fun a => pay θ (P.b ∘ a) f

theorem hybrid (P : Pair L s B ε) (ok : Ok ∅ N t)
    (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1/8) (radius : r = 2*B*s)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (scale : exp (64*r^4*n*θ^2 + 1024*r^4*N*θ) ≤ n) :
    |experiment P P.weak θ (eval t) - experiment P P.strong θ (eval t)| ≤
      4*(n:ℝ)^2*(1/2:ℝ)^L := by
  let H (k : ℕ) (i : Fin n) := if i.val < k then P.strong else P.weak
  let f (a : Fin n → Idx L) := pay θ (P.b ∘ a) (eval t)
  let E (k : ℕ) := (Law.joint (H k)).E f
  let c := 4*n*(1/2:ℝ)^L
  have adj (k : ℕ) (hk : k < n) : |E k-E (k+1)| ≤ c := by
    let i : Fin n := ⟨k,hk⟩
    have upd (p : Law (Idx L)) (a : Fin n → Idx L) :
        p.E (fun b => f (Function.update a i b)) =
        p.E (fun b => pay θ (Function.update (P.b ∘ a) i (P.b b)) (eval t)) := by
      congr 1
      funext b
      have e : P.b ∘ (Function.update a i b) = Function.update (P.b ∘ a) i (P.b b) := by
        funext j
        by_cases h : j=i <;> simp [h]
      unfold f;rw [e]
    have step : H (k+1) = Function.update (H k) i P.strong := by
      funext j
      by_cases h : j=i
      · subst j; simp [H,i]
      rw [Function.update_of_ne h]
      have he : j.val ≠ k := fun e => h (Fin.ext e)
      unfold H
      split <;> split <;> first | rfl | omega
    have cur : H k i = P.weak := by simp [H,i]
    unfold E
    rw [step,Law.resample,Law.fresh (H k) i f,cur]
    apply Law.absolute
    intro a
    rw [upd,upd]
    exact one P ok i _ hs hr hr' radius (fun j =>
      (P.bound hs radius (a j)).trans (by linarith)) hθ hθ1 scale
  have chain (k : ℕ) (hk : k ≤ n) : |E 0 - E k| ≤ k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (abs_sub_le _ (E k) _).trans ((add_le_add (ih (by omega)) (adj k hk)).trans_eq ?_)
      push_cast;ring
  have a : E 0 = experiment P P.weak θ (eval t) := by simp [E,H,f,experiment]
  have b : E n = experiment P P.strong θ (eval t) := by
    have eq : H n = fun _ => P.strong := by funext i; simp [H,i.isLt]
    unfold E; rw [eq]; rfl
  rw [← a,← b]
  exact (chain n le_rfl).trans_eq (by unfold c; ring)


def lawOnBoards (n : ℕ) (P : Pair L s B ε) (ν : Law (Idx L)) (θ : ℝ) : Law (Board n) :=
  (Law.joint (fun _ : Fin n => ν)).mix fun z =>
    (marks n θ).mix (bits θ (P.b ∘ z))

theorem onBoards (P : Pair L s B ε) (ν : Law (Idx L)) (θ : ℝ) (f : Board n → ℝ) :
    (lawOnBoards n P ν θ).E f = experiment P ν θ f := by
  simp only [lawOnBoards,experiment,pay,Law.average]

#print axioms hybrid
end
end Matched.Center