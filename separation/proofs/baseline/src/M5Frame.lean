import M5Walk
import W4See

namespace Review.Engine
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η : ℝ}

variable {k d : ℕ} {x : Flow n} {S : Team n}

structure Sheet (J : ℕ) (η : ℝ) (S : Team n) (t : ℕ) (x : Flow n) (d k : ℕ) where
  L : Box n
  count : L.card ≤ k*(d+2)
  y : Grid n J → Flow n
  run : ∀ a, Run η S (board a) t x k (y a)
  visible : ∀ R : Box n, L ⊆ R → ∀ a b, sameOn (board a) (board b) (rectangle R) →
    (y a).f = (y b).f ∧ ∀ c ∈ R, (y a).W (true,c.1) = (y b).W (true,c.1) ∧
      (y a).W (false,c.2) = (y b).W (false,c.2)

variable [NeZero n]
theorem use_ok (hs : ∀ b,(b,0) ∈ S) (c : Cell n) : on S (useCell S c) := by
  unfold useCell
  split
  · assumption
  · exact ⟨hs true,hs false⟩

def Sheet.more (B : Sheet J η S t x d k) (hs : ∀ b,(b,0) ∈ S)
    (L : Box n) (f : Grid n J → Cell n) (hc : L.card ≤ d+1) (hf : ∀ a, f a ∈ L)
    {G : ℝ} (know : ∀ a b, (∀ c ∈ L, accept x (B.y a) S G c =
       accept x (B.y b) S G c) → f a = f b) :
    Sheet J η S t x d (k+1) where
  L := B.L ∪ insert (0,0) L
  count := (card_union_le ..).trans (by
    have v := B.count
    have l := card_insert_le ((0,0):Cell n) L
    rw [Nat.succ_mul]
    omega)
  y a := move η S (board a) (t+k) (B.y a) (useCell S (f a))
  run a := (B.run a).add _ (use_ok hs _)
  visible R hr a b agree := by
    have l : B.L ⊆ R := fun _ h => hr (mem_union_left _ h)
    have r : L ⊆ R := fun _ h => hr (mem_union_right _ (mem_insert_of_mem h))
    obtain ⟨p,q⟩ := B.visible R l a b agree
    have e : f a=f b := know a b (fun c hc => by
      obtain ⟨e1,e2⟩ := q c (r hc)
      unfold accept prodW mass
      rw [e1,e2])
    rw [← e]
    have m : useCell S (f a) ∈ R := by
      unfold useCell
      split
      · exact r (hf a)
      · exact hr (mem_union_right _ (mem_insert_self ..))
    have w : board a (useCell S (f a)) = board b (useCell S (f a)) :=
      agree _ (mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩)
    refine ⟨by simp only [move,p],?_⟩
    intro c hc
    have e1 := eq_gain (i:=(true,c.1)) w (agree _ (mem_product.mpr
      ⟨mem_image_of_mem Prod.fst (a:=c) hc,mem_image_of_mem Prod.snd (a:=useCell S (f a)) m⟩))
    have e2 := eq_gain (i:=(false,c.2)) w (agree _ (mem_product.mpr
      ⟨mem_image_of_mem Prod.fst (a:=useCell S (f a)) m,mem_image_of_mem Prod.snd (a:=c) hc⟩))
    simp only [move,nextW,mass,e1,e2,(q c hc).1,(q c hc).2,and_self]

set_option maxHeartbeats 750000 in
theorem sheet (h : 0<J) (hs : ∀ b,(b,0) ∈ S) (hx : Sound x)
    (he : 0<η) (hu : η≤1/16) (w : Grid n J → ℝ) (hw : ∀ a, 0 ≤ w a) (t d : ℕ)
    (hk : k≤b) :
    ∃ B : Sheet J η S t x d k, E w (fun a => credit (B.y a)) ≤
      (∑ a,w a)*(credit x + k*(2*n/(n:ℝ)^4+(1-exp (-(4*(5/4*η*b))))^d)) := by
  induction k with
  | zero =>
    refine ⟨⟨∅,by simp,fun _ => x,fun _ => .nil,fun _ _ _ _ _ =>
      ⟨rfl,fun _ _ => ⟨rfl,rfl⟩⟩⟩,?_⟩
    simp [E,←sum_mul]
  | succ k ih =>
    obtain ⟨B,H⟩ := ih (by omega)
    let G := 5/4*η*b
    let δ := exp (-(4*G))
    have dg : δ ≤ 1 := Real.exp_le_one_iff.mpr (by unfold G; exact neg_nonpos.mpr (by positivity))
    have prop (a : Grid n J) := proposal hx ((B.run a).sound hx)
      ((B.run a).near hx he hu h (show k≤b by omega)) hs he hu h a (t+k)
    obtain ⟨L,f,len,mem,know,e⟩ := Thin.lottery d (base x S)
      (fun a => accept x (B.y a) S G)
      (fun a c => cost η S (board a) (t+k) (B.y a) (useCell S c)) w
      (prop (Classical.arbitrary _)).1 (fun a => (prop a).2.1)
      (fun a _ => cost_hi ((B.run a).sound hx) _ _ _ _ _) hw (exp_pos _) dg
      (fun a => (prop a).2.2.1) (fun a => (prop a).2.2.2)
    let B' := B.more hs L f len mem know
    refine ⟨B',?_⟩
    change E w (fun a => credit (B'.y a) - credit (B.y a) - 2*n/(n:ℝ)^4) ≤
      (1-δ)^d*(∑ a,w a) at e
    rw [E_sub,E_sub] at e
    unfold E at e
    rw [←sum_mul] at e
    unfold E at H ⊢
    push_cast
    unfold δ G at e
    linarith only [e,H]

#print axioms sheet
end
end Review.Engine
