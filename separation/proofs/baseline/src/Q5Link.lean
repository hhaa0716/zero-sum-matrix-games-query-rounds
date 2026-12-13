import Q5Line
import Q5Run

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b P d : ℝ}

variable {H E₀ F₀ V : ℝ} {R : ℕ → ℕ}

theorem On.dep {S : Grid n J → Prop} {Y : I → Type} [Fintype I] (hc : 0≤c) (u : I → Grid n J → ℝ)
    (v : ∀ i,Grid n J → Y i → ℝ) (h : ∀ i,On S r c (u i) (v i)) :
    On S r c (fun a => ∑ i,u i a) (fun a (y : ∀ i,Y i) => ∑ i,v i a (y i)) := by
  intro w hw supp
  choose P hp using fun i => h i w hw supp
  let ask : Requests n J := fun a j => univ.biUnion fun i => (P i).ask a j
  have old (i : I) (a b) (k) (e : agree ask a b k) : agree (P i).ask a b k :=
    fun j hj l hl => e j hj l (mem_biUnion.mpr ⟨i,mem_univ _,hl⟩)
  let Q : Plan n J r (∀ i,Y i) := ⟨ask,fun a i => (P i).out a,
    fun j hj a b e => biUnion_congr rfl (fun i _ => (P i).step _ hj _ _ (old i a b j e)),
    fun a b e => funext (fun i => (P i).obs a b (old i a b _ e))⟩
  refine ⟨Q,?_⟩
  have total := sum_le_sum (s:=univ) (fun i _ => hp i)
  rw [E_sum]
  apply le_trans _ total
  rw [←E_sum w (fun a i => v i a ((P i).out a) + c*paid (P i).ask a r)]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  dsimp only
  rw [sum_add_distrib,←mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hc
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  unfold paid
  rw [sum_comm (s:=univ)]
  exact sum_le_sum fun j _ => card_biUnion_le


namespace Line
variable [NeZero n] {s : Tuning T} (L : Line n J T K s V E₀ F₀ d R)

def beginAt (u : Team n) (i : Label n) := L.first (decide (i∈u))

theorem start_bound (A : Board n) (u : Team n) (F : ℕ → Path n K) :
    L.bank H A F (fun _ => 1) (L.beginAt u) ≤ 2*s.d + s.P*u.card + V*T*H := by
  unfold bank
  apply add_le_add _ le_rfl
  have high := sum_le_sum (s:=univ) (fun i _ => L.initial A F i (decide (i∈u))
    (cmp A i) (token T K 0 (fun _ => 1) i) ((cmp_light A).1 i) (by simp [token]))
  simp only [sum_add_distrib,←sum_mul,←mul_sum,decide_eq_true_eq,←card_mark] at high
  exact high.trans (add_le_add (mul_le_mul_of_nonneg_right (cmp_light A).2 s.dp.le) le_rfl)

def channel {N : ℕ} (hT : 0<T) (hK : 0<K) (hV : 0≤V)
    (op : Staged n T K) (cap : 1≤s.P*((N:ℝ)-H)) :
    Channel n J T K N s.c H (fun a => 2*s.d+s.P*a+V*T*H) (2*n*E₀+2*F₀)
      ((d+2)/T) R where
  Meter := fun t => Label n → L.Data t
  team := L.team
  bank := L.bank H
  seed := L.beginAt
  first := by
    intro u
    ext i
    simp [team,beginAt,L.seed]
  start := L.start_bound
  stable := by
    intro t A F F' W v h
    unfold bank
    congr 1
    exact sum_congr rfl (fun i _ => L.stable A F F' i (v i) _ _ h)
  floor := fun ht A F W v _ h => L.admissible hV ht A F W v h cap
  move := by
    intro t ht F Z W W' v S z safe valid
    let X := fun i => {y : L.Data (t+1) // L.kept (v i)=true → L.kept y=true}
    have step (i) := L.step ht F Z i (v i) (token T K t W i) (token T K (t+1) W' i) S z
      (fun a ha y => safe a ha i (mem_filter.mpr ⟨mem_univ _,y⟩))
      (fun a ha => (op.1 _ ht W' (valid a ha) i).1)
    have many := On.dep (Y:=X) s.cp.le _ _ step
    let pack (y : ∀ i,X i) : {w : Label n → L.Data (t+1) // L.team v ⊆ L.team w} :=
      ⟨fun i => (y i).val, fun i hi => mem_filter.mpr
        ⟨mem_univ _,(y i).property (mem_filter.mp hi).2⟩⟩
    apply many.convert pack
    intro a _ y
    have eq : ∑ i, cmp (board a) i = 2 := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      change (∑ i,(dual (board a)).p.val i)+(∑ i,(dual (board a)).q.val i) = 2
      rw [(dual (board a)).p.property.2,(dual (board a)).q.property.2]
      norm_num
    simp only [bank,pack,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_mul,eq]
    simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  finish := by
    intro A F Z W v hw sm pay low
    apply finish_tally hT hK A F Z pay (fun i => L.risk A F i (v i) (token T K T W i))
      (fun i => L.pos le_rfl _ _ _ _ _) (fun i => L.final A F i _ _ (op.1 _ le_rfl W hw i))
    have bound := L.bank_le hV le_rfl A F W v sm
    exact le_trans (le_add_of_nonneg_right (mul_nonneg s.pp.le (Nat.cast_nonneg _)))
      (bound.trans (by linarith))

include L in
theorem solve (hJ : 0<J) (hT : 0<T) (hK : 0<K) (hV : 0≤V) (hH : 0≤H)
    (hn : 2≤n) (op : Staged n T K) (seed : Seeding n T K m H e)
    (nonneg : 0≤2*n*E₀+2*F₀) {N : ℕ}
    (cap : 1≤s.P*((N:ℝ)-H)) (hard : 1 ≤ s.c*q)
    (risk : e + (2*(n:ℝ)/n^4 + 2*s.d + s.P*(m+2:ℝ)+V*T*H) +
      T*(stageRisk n K + s.c*Engine.stageCost n T K N + (2*n*E₀+2*F₀)) ≤ e') :
    Can (∑ j ∈ range T,(4096+R j)) q e'
      (fun (a : Grid n J) v => |v-Paper01.Upper.IntervalSolver.gameValue
        (realGame (board a))| ≤ (d+2)/T) := by
  have init : 0 ≤ 2*(n:ℝ)/n^4 + 2*s.d + s.P*(m+2:ℝ)+V*T*H := by
    have := s.dp;have := s.pp;positivity
  have x := Channel.extra_nn (K:=K) (N:=N) (T:=T) (n:=n) s.cp.le nonneg
  have nn : e≤e' := by
    unfold Channel.extra at x
    linarith only [init,risk,mul_nonneg (Nat.cast_nonneg T) x]
  apply (L.channel hT hK hV op cap).solve op hn hJ s.cp.le nonneg seed nn hard
  intro a ha
  unfold Channel.extra
  have ma : (a:ℝ) ≤ m+2 := by exact_mod_cast ha
  linarith only [risk,mul_le_mul_of_nonneg_left ma s.pp.le]

#print axioms solve
end Line
end
end Review

