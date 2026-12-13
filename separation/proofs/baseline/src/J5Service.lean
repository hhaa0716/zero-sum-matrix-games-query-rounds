import J5Protect
import J5Realize
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

open Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
variable [NeZero n]

def Complete (S : Screen n T K) (N : ℕ) (u : Team n) (A : Board n) (v : View n T K) :=
  Sound N T u (timeline S K A) v.1 ∧ v.2=actual T A v.1 ∧ Intervals A v.1

def Few (H : ℝ) (A : Board n) (v : View n T K) :=
  ∀ t≤v.1.done, ((Engine.hot t A (paths v.1)).card:ℝ) ≤ H

def RawSolution {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (S : Screen n T K)
    (q e : ℝ) (ok : Ω → Board n → View n T K → Prop) :=
  ∃ (Q : Ω → Rule (Cell n) ℚ) (out : Ω → Transcript (Cell n) ℚ → View n T K),
    let tr := fun (g : Ω) (A : Board n) => Paper01.Adaptive.run (Q g) (fun _ => A) (T*rate S)
    (∀ g A, (addresses (tr g A)).card = queryCount (tr g A) ∧
      (queryCount (tr g A):ℝ) ≤ q) ∧
    ∀ A : Board n, (∀ c,A c ∈ Set.Icc (0:ℚ) 1) →
      E p (fun g => mark (¬ok g A (out g (tr g A)))) ≤ e

def Service (N T K : ℕ) (u : Team n) (base e : ℝ) :=
  ∃ p : Tickets K T K N u → ℝ, Prob p ∧
    ∀ S : Screen n T K, RawSolution p S (base+T*S.budget) e (fun _ => Complete S N u)

abbrev Bundle (n T K N m : ℕ) [NeZero n] :=
  (f : Path n m) × Tickets K T K N (team f)

def joint (p : ∀ f : Path n m, Tickets K T K N (team f) → ℝ) (g : Bundle n T K N m) :=
  tuple m (pairProb n) g.1 * p g.1 g.2

def Seeded (n N T K m : ℕ) [NeZero n] (H base e : ℝ) :=
  ∃ p : ∀ f : Path n m, Tickets K T K N (team f) → ℝ,
    (∀ f, Prob (p f)) ∧ Prob (joint p) ∧
    ∀ S : Screen n T K, RawSolution (joint p) S (base+T*S.budget) e
      (fun g A v => Complete S N (team g.1) A v ∧ Few H A v)

def baseCost (n T K N : ℕ) := T*(fee n T K (2*N)+(K:ℝ))

omit [NeZero n] in
theorem charge (S : Screen n T K) (N : ℕ) :
    billAll S N = baseCost n T K N + T*S.budget := by
  unfold billAll baseCost billRate
  ring

theorem service (h : Actor n T K) (hK : 0<K) (hn : 2≤(n:ℝ)) (sz : K=size n T)
    (N : ℕ) {u : Team n} (gu : guarded u)
    (budget : baseCost n T K N ≤ q) (err : risk n T K ≤ e) :
    Service N T K u q e := by
  obtain ⟨p,hp,pr⟩ := common h hK hn N gu
  refine ⟨p,hp,fun S => ?_⟩
  choose Q out g using fun z : Tickets K T K N u => realized S z
  refine ⟨Q,out,fun z A => ⟨(g z A).1, (g z A).2.1.trans ?_⟩,fun A hA => ?_⟩
  · rw [charge]; exact add_le_add budget le_rfl
  apply le_trans _ ((pr (timeline S K A)).trans err)
  apply E_mono hp
  intro z
  rw [(g z A).2.2]
  by_cases hit : Sound N T u (timeline S K A) (machine z (timeline S K A))
  · have good : Complete S N u A (machine z (timeline S K A),
        actual T A (machine z (timeline S K A))) :=
      ⟨hit,rfl,(hit.1.protect hK sz hA).past⟩
    simp [good,hit,mark]
  · simp only [mark,hit,not_false_eq_true,if_true]
    split <;> norm_num

theorem joint_sum (p : ∀ f : Path n m, Tickets K T K N (team f) → ℝ)
    (f : Bundle n T K N m → ℝ) :
    E (joint p) f = E (tuple m (pairProb n)) fun x => E (p x) fun z => f ⟨x,z⟩ := by
  unfold E
  rw [Fintype.sum_sigma]
  simp only [joint,mul_sum,mul_assoc]

theorem seeded (h : Actor n T K) (hK : 0<K) (hn : 2≤(n:ℝ)) (sz : K=size n T)
    (N : ℕ) (d : Draws n T K m H η)
    (budget : baseCost n T K N ≤ q) (err : risk n T K + η ≤ e) :
    Seeded n N T K m H q e := by
  choose p hp pr using fun f : Path n m => common h hK hn N (d.1 f).1
  have pu := iid_prob (prob (n:=n)) m
  have pp : Prob (joint p) := by
    refine ⟨fun z => mul_nonneg (pu.1 _) ((hp _).1 _),?_⟩
    rw [Fintype.sum_sigma]
    simp only [joint,←mul_sum,fun f => (hp f).2,mul_one,pu.2]
  refine ⟨p,hp,pp,fun S => ?_⟩
  choose Q out g using fun z : Bundle n T K N m => realized S z.2
  refine ⟨Q,out,fun z A => ⟨(g z A).1, (g z A).2.1.trans ?_⟩,fun A hA => ?_⟩
  · rw [charge];exact add_le_add budget le_rfl
  rw [joint_sum]
  apply le_trans _ (le_trans (add_le_add (le_refl (risk n T K)) (d.2.1 A)) err)
  rw [← E_const pu (risk n T K),← E_add]
  apply E_mono pu
  intro f
  apply le_trans _ (add_le_add (pr f (timeline S K A)) le_rfl)
  rw [← E_const (hp f) (mark _),← E_add]
  apply E_mono (hp f)
  intro z
  rw [(g ⟨f,z⟩ A).2.2]
  by_cases hit : Sound N T (team f) (timeline S K A) (machine z (timeline S K A))
  · have v := hit.1.protect hK sz hA
    have good : Complete S N (team f) A (machine z (timeline S K A),
        actual T A (machine z (timeline S K A))) := ⟨hit,rfl,v.past⟩
    by_cases c : Cover T K H A (team f)
    · have hot : Few H A (T:=T) (machine z (timeline S K A),
          actual T A (machine z (timeline S K A))) := v.hot hit.2.1 c
      simp [mark,good,hot,hit,c]
    · simp only [mark,hit,c,not_false_eq_true,not_true_eq_false,if_false,if_true]
      split <;> norm_num
  · simp only [mark,hit,not_false_eq_true,if_true]
    split <;> split <;> norm_num

#print axioms service
#print axioms seeded
end
end Review.Engine.Paired