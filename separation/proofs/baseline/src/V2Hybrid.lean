import V2Compiler
import V2Priors
import TapeTest

namespace Matched
open Finset Real Posterior.Records
open scoped Classical
noncomputable section

variable {n N L : ℕ} {s B ε θ r : ℝ} {t : DT n}

def Pair.weak (P : Pair L s B ε) : Law (Idx L) := ⟨P.p,P.nonnegP,P.normP⟩
def Pair.strong (P : Pair L s B ε) : Law (Idx L) := ⟨P.q,P.nonnegQ,P.normQ⟩

theorem Pair.bound (P : Pair L s B ε) (hs : 0 < s) (radius : r = 2*B*s)
    (i : Idx L) : |P.b i| ≤ r/2 := by
  rw [radius,abs_le]
  have ha : P.b i ≤ 0 := by
    cases i with
    | none => exact P.zero.le
    | some j => linarith [P.hi j]
  have h0 := P.lo none
  rw [P.zero] at h0
  constructor <;> nlinarith [P.lo i]

theorem one (P : Pair L s B ε) (ok : Ok ∅ N t) (i : Fin n) (v : Row n)
    (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1/8) (radius : r = 2*B*s)
    (hv : ∀ j, |v j| ≤ r) (hθ : 0 < θ) (hθ1 : θ < 1)
    (scale : exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n) :
    |P.weak.E (fun k => pay θ (Function.update v i (P.b k)) (eval t)) -
     P.strong.E (fun k => pay θ (Function.update v i (P.b k)) (eval t))| ≤
      4*n*(1/2:ℝ)^L := by
  obtain ⟨T,hT,H,e⟩ := full ok i v (by linarith : r ≤ 1) hv hθ.le hθ1.le
  have d := policy_l1 H univ P.b P.p P.q L hθ hθ1 hr hr'
    (fun j _ => P.bound hs radius j) (fun j _ => P.nonnegP j) (fun j _ => P.nonnegQ j)
    P.normP P.normQ P.matched scale
  let W (k : Idx L) (a : Leaf n) := prob Leaf.d Leaf.y Leaf.u θ (P.b k) a
  have h (p : Law (Idx L)) :
      p.E (fun k => pay θ (Function.update v i (P.b k)) (eval t)) =
      ∑ a ∈ T, (∑ k, p.wt k * W k a) * a.reward := by
    have eq (k : Idx L) := e (P.b k) ((P.bound hs radius k).trans (by linarith))
    simp only [Law.E,eq,Finset.mul_sum]
    rw [sum_comm]
    simp only [W,sum_mul,mul_assoc]
  rw [h,h,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ d
  apply sum_le_sum
  intro a ha
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hT a ha)

def experiment (P : Pair L s B ε) (priorLaw : Law (Idx L)) (θ : ℝ) (f : Board n → ℝ) :=
  (Law.joint (fun _ : Fin n => priorLaw)).E fun a => pay θ (P.b ∘ a) f

theorem hybrid (P : Pair L s B ε) (ok : Ok ∅ N t)
    (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1/8) (radius : r = 2*B*s)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (scale : exp (2*r^2*(8*n*θ^2) + 1024*r^4*N*θ) ≤ n) :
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

theorem indistinguishable (P : Pair L s B ε) (ok : Ok ∅ N t)
    (hs : 0 < s) (hB : 0 < B) (hn : 1 ≤ (n:ℝ)) (hL : 40 * log n ≤ L)
    (hr : 2*B*s ≤ 1/8) (hθ : 0 < θ) (hθ1 : θ < 1)
    (prior : θ = 100 * log n / (n*s^2))
    (cap : (N:ℝ) ≤ (n:ℝ)/(10^9 * B^4*s^2))
    (wide : 1280000*B^2*log n ≤ n*s^2) :
    |experiment P P.weak θ (eval t) - experiment P P.strong θ (eval t)| ≤ 4/(n:ℝ)^3 :=
  (hybrid P ok hs (by positivity) hr rfl hθ hθ1
    (finite_scale hs hB hn rfl prior cap wide)).trans (tail hn hL)

#print axioms one
#print axioms hybrid
#print axioms indistinguishable
end
end Matched

