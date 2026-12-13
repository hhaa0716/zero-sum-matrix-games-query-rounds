import Batch2Count

namespace Batch2
open Finset Real
open scoped Classical
noncomputable section

variable {Ω I Ht : Type} [Fintype Ω] [Fintype I]
variable {μ : Ω → ℝ} {P : ℕ → Ω → Ω → ℝ} {F : ℕ → Ω → Ht}
variable {T : ℕ} {v : ℕ → Ω → I → ℝ} {X : Ω → I → ℝ} {w : Ω → ℝ}

def tail (P : ℕ → Ω → Ω → ℝ) (v : ℕ → Ω → I → ℝ)
    (T : ℕ) (h : ℝ) (X : Ω → I → ℝ) (w : Ω → ℝ) (x : Ω) :=
  ∑ t ∈ range T, E (P t x) (fun y => short h (w x) (X x) (v t y))

theorem path_round (k : Kernel μ F P T)
    (bounded : ∀ t < T, ∀ y i, v t y i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (fit : ∀ t < T, ∀ x, w x ≤ E (X x) (v t x))
    (j : ℕ) (h : ℝ) (pos : 0 < h) (hh : h ≤ 1)
    (D : Ω → ℝ)
    (dom : ∀ x (a : Sym I (draws j h)) (m : Fin (levels h)),
      score P T (fun t y => hit h ((m.val:ℝ)*h/8) a (v t y)) x ≤ D x)
    (x : Ω) :
    tail P v T h X w x ≤ 2*D x + 2*T*exp (-4*(j+1:ℝ)) := by
  obtain ⟨m,hz,hz'⟩ := level_approx pos (hw x)
  obtain ⟨hr,rd,_⟩ := draw_bounds j pos hh
  let z := (m.val:ℝ)*h/8
  let R := tuple (draws j h) (X x)
  let f := fun (a : Fin (draws j h) → I) t y => hit h z (bag a) (v t y)
  let u := exp (-4*(j+1:ℝ))
  have hR : Prob R := iid_prob (hp x) _
  have hD : E R (fun a => score P T (f a) x) ≤ D x :=
    (E_mono hR (g:=fun _ => D x) (fun a => dom x (bag a) m)).trans_eq (E_const hR _)
  unfold score at hD
  rw [E_range] at hD
  let g := fun t => E (P t x) (fun y => short h (w x) (X x) (v t y))
  have single (t : ℕ) (ht : t < T) :
      g t ≤ 2*E R (fun a => alpha*E (P t x) (f a t)-f a t x) + 2*u := by
    have a := false_hit (hp x) (bounded t ht x) hr pos hz' (fit t ht x) rd
    have fa : E R (fun a => f a t x) ≤ u := a
    have b : g t ≤ 2*alpha * E (P t x) (fun y => E R (fun a => f a t y)) := by
      rw [← E_mul]
      apply E_mono (k.valid t ht x)
      intro y
      exact true_hit (hp x) (bounded t ht y) hr pos hz rd
    rw [E_sub,E_mul,exchange R (P t x) (fun a => f a t)]
    linarith
  apply (sum_le_sum (s:=range T) (fun t ht => single t (mem_range.mp ht))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  unfold u;linarith

theorem tail_mean [Nonempty I] (k : Kernel μ F P T)
    (bounded : ∀ t < T, ∀ y i, v t y i ∈ Set.Icc (0:ℝ) 1)
    (adapt : ∀ t < T, Known (F (t+1)) (v t))
    (hp : ∀ x, Prob (X x)) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (fit : ∀ t < T, ∀ x, w x ≤ E (X x) (v t x))
    (j : ℕ) (h : ℝ) (pos : 0 < h) (hh : h ≤ 1)
    (H L : ℝ) (ht : 0 < (T:ℝ)) (hnt : (T:ℝ) ≤ Fintype.card I)
    (hL : L = 1 + log (Fintype.card I/(T:ℝ))) (hl : 1 ≤ L)
    (hH : T*H^2 = L) (scale : h=2^j*H) :
    E μ (tail P v T h X w) ≤ 80 * (j+1:ℝ)^2 * L / h^2 + 2*T*exp (-4*(j+1:ℝ)) := by
  let f (bm : Family I j h) t y := hit h ((bm.2.val:ℝ)*h/8) bm.1 (v t y)
  have hf (bm : Family I j h) (t : ℕ) (ht : t < T) : Known (F (t+1)) (f bm t) := by
    intro x y he
    unfold f
    rw [adapt t ht x y he]
  have ind (bm : Family I j h) (t : ℕ) (_ : t < T) (x : Ω) :
      f bm t x = 0 ∨ f bm t x = 1 := by unfold f hit;split <;> simp
  let : Nonempty (Family I j h) :=
    ⟨bag (fun _ => Classical.arbitrary I),⟨0,by unfold levels;omega⟩⟩
  obtain ⟨D,dom,avg⟩ := finite_tests k f hf ind
  have count := family_count I T L H h j ht hnt hL hl hH scale pos hh
  have e := E_mono k.prob (path_round k bounded hp hw fit j h pos hh D
    (fun x b m => dom x (b,m)))
  rw [E_add,E_mul,E_const k.prob] at e
  apply e.trans
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left (avg.trans count) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms path_round
#print axioms tail_mean
end
end Batch2

