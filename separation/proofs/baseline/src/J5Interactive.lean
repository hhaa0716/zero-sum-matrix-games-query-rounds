import J5Compute
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

namespace Controller
open Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
variable [NeZero n] {σ β Γ : Type}

def Correct (S : Controller n T K σ) (N : ℕ) (u : Team n)
    (H : ℝ) (A : Board n) (x : Page n K) :=
  Sound N T u (scenario S K A) x ∧ Intervals A x ∧
    ∀ t≤x.done, ((Engine.hot t A (paths x)).card:ℝ) ≤ H

def Handles (S : Controller n T K σ) (u : Team n)
    (p : Tickets K T K N u → ℝ) (H base : ℝ) (A : Board n)
    (Q : Tickets K T K N u → Rule (Cell n) ℚ)
    (out : Tickets K T K N u → Transcript (Cell n) ℚ → Receipt n T K σ) :=
  let tr := fun g => Paper01.Adaptive.run (Q g) (fun _ => A) (window S 0 T)
  let x := fun g => (out g (tr g)).1
  (∀ g, (addresses (tr g)).card=queryCount (tr g) ∧
      (queryCount (tr g):ℝ) ≤ base + spent S A (x g) ∧
      out g (tr g) = recorded S A (x g)) ∧
  ((∀ c,A c ∈ Set.Icc (0:ℚ) 1) →
    E p (fun g => mark (¬Correct S N u H A (x g))) ≤ risk n T K + mark (¬Cover T K H A u))

theorem handle (S : Controller n T K σ) (hK : 0<K) (sz : K=size n T)
    (cost : baseCost n T K N ≤ q) (H : ℝ)
    {u : Team n} (p : Tickets K T K N u → ℝ) (hp : Prob p)
    (ok : ∀ a,E p (fun g => mark (¬Sound N T u a (machine g a))) ≤ risk n T K) :
    ∃ Q out, ∀ A, Handles S u p H q A Q out := by
  choose Q out g using fun z : Tickets K T K N u => realize S z
  refine ⟨Q,out,fun A => ⟨fun z => ?_,fun hA => ?_⟩⟩
  · dsimp only
    rw [(g z A).2.2]
    exact ⟨(g z A).1,(g z A).2.1.trans (add_le_add cost le_rfl),rfl⟩
  apply le_trans _ (add_le_add (ok (scenario S K A)) le_rfl)
  rw [← E_const hp (mark _),← E_add]
  apply E_mono hp
  intro z
  dsimp only
  rw [(g z A).2.2]
  by_cases hit : Sound N T u (scenario S K A) (machine z (scenario S K A))
  · have v := hit.1.protect hK sz hA
    by_cases c : Cover T K H A u
    · have win : Correct S N u H A (machine z (scenario S K A)) :=
        ⟨hit,v.past,v.hot hit.2.1 c⟩
      simp [recorded,mark,win,hit,c]
    · simp only [mark,hit,c,not_false_eq_true,not_true_eq_false,if_false,if_true]
      split <;> norm_num
  · simp only [mark,hit,not_false_eq_true,if_true]
    split <;> split <;> norm_num

variable [Fintype β]

/-- U supplies the initial retained sets. The machine lottery is fixed before any
screening controller and its private random tape are chosen. All costs are pathwise. -/
def Interactive (N T K : ℕ) (U : β → Team n) (prior : β → ℝ) (H base e : ℝ) :=
  Prob prior ∧ ∃ p : ∀ z, Tickets K T K N (U z) → ℝ, (∀ z, Prob (p z)) ∧
    ∀ (σ Γ : Type) [Fintype Γ] (μ : Γ → ℝ), Prob μ →
    ∀ S : β → Γ → Controller n T K σ,
    ∃ (Q : ∀ z, Γ → Tickets K T K N (U z) → Rule (Cell n) ℚ)
      (out : ∀ z, Γ → Tickets K T K N (U z) → Transcript (Cell n) ℚ → Receipt n T K σ),
    ∀ A : Board n,
      let tr := fun z d g => Paper01.Adaptive.run (Q z d g) (fun _ => A) (window (S z d) 0 T)
      let x := fun z d g => (out z d g (tr z d g)).1
      (∀ z d g, (addresses (tr z d g)).card=queryCount (tr z d g) ∧
        (queryCount (tr z d g):ℝ) ≤ base + spent (S z d) A (x z d g) ∧
        out z d g (tr z d g) = recorded (S z d) A (x z d g)) ∧
      ((∀ c,A c ∈ Set.Icc (0:ℚ) 1) →
        E prior (fun z => E μ (fun d => E (p z)
          (fun g => mark (¬Correct (S z d) N (U z) H A (x z d g))))) ≤ e)

theorem interactive (h : Actor n T K) (hK : 0<K) (hn : 2≤(n:ℝ)) (sz : K=size n T)
    (U : β → Team n) (prior : β → ℝ) (p0 : Prob prior)
    (ok : ∀ z, guarded (U z))
    (cov : ∀ A, E prior (fun z => mark (¬Cover T K H A (U z))) ≤ η)
    (budget : baseCost n T K N ≤ q) (err : risk n T K + η ≤ e) :
    Interactive N T K U prior H q e := by
  choose p hp pr using fun z => common h hK hn N (ok z)
  refine ⟨p0,p,hp,?_⟩
  intro σ Γ _ μ hpμ S
  choose Q out g using fun z d => handle (S z d) hK sz budget H (p z) (hp z) (pr z)
  refine ⟨Q,out,fun A => ⟨fun z d => (g z d A).1,fun hA => ?_⟩⟩
  apply le_trans _ ((add_le_add (le_refl (risk n T K)) (cov A)).trans err)
  rw [← E_const p0 (risk n T K),← E_add]
  apply E_mono p0
  intro z
  exact le_trans (E_mono hpμ (fun d => (g z d A).2 hA)) (E_const hpμ _).le

#print axioms interactive
end Controller
end
end Review.Engine.Paired