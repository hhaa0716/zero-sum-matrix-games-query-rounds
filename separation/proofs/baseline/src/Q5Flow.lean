import Q5Quest

namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M r t k K T : ℕ} {X Y I : Type} {q e q' e' c : ℝ}

open Review.Engine
variable {b L P d : ℝ}

namespace Channel
variable {N : ℕ} {H inc err : ℝ} {start : ℕ → ℝ} {R : ℕ → ℕ}
    (C : Channel n J T K N c H start inc err R)

structure State (t : ℕ) where
  F : ℕ → Path n K
  Z : ℕ → ℝ
  W : Weights n
  data : C.Meter t

def Valid (u : Team n) (A : Board n) (x : C.State t) :=
  Seen T K t H A u x.F x.Z x.W ∧ u ⊆ C.team x.data

def worth (u : Team n) (A : Board n) (x : C.State t) (i : ℕ) :=
  if C.Valid u A x then min 1 (C.bank A x.F x.W x.data + loss x.W + c*i) else 1

theorem worth_le (u : Team n) (A : Board n) (x : C.State t) (i : ℕ) :
    C.worth u A x i ≤ 1 := by unfold worth;split;exact min_le_left _ _;exact le_rfl

def entry (x : C.State t) : Input n := ⟨x.W,C.team x.data⟩

def middle (u : Team n) (x : C.State t) (i : ℕ) (a : Grid n J) (y : Result n K) (j : ℕ) :=
  if C.Valid u (board a) x ∧ Cert T t (C.entry x) a y then
    min 1 (C.bank (board a) x.F x.W x.data + loss y.W + c*(i+j:ℕ) + inc) else 1

def extra (n T K N : ℕ) (c inc : ℝ) :=
  stageRisk n K + c*Engine.stageCost n T K N + inc

theorem extra_nn (hc : 0≤c) (hi : 0 ≤ inc) :
    0 ≤ extra n T K N c inc := by unfold extra stageRisk Engine.stageCost;positivity

theorem move1 [NeZero n] (op : Staged n T K) (hJ : 0<J) (hc : 0≤c) (hi : 0 ≤ inc)
    (ht : t<T) (u : Team n) (base : ∀ b,(b,0)∈u) (x : C.State t) (i : ℕ) :
    Quest 4096 (fun a : Grid n J => C.worth u (board a) x i + extra n T K N c inc)
      (C.middle u x i) := by
  let S := fun a : Grid n J => C.worth u (board a) x i < 1
  have old (a) (h : S a) : C.Valid u (board a) x ∧
      C.worth u (board a) x i = C.bank (board a) x.F x.W x.data + loss x.W + c*i := by
    unfold S worth at h
    split at h
    · rename_i y
      refine ⟨y,?_⟩
      unfold worth
      rw [if_pos y,min_eq_right (by exact le_of_lt ((min_lt_iff.mp h).resolve_left (lt_irrefl _)))]
    exact (lt_irrefl _ h).elim
  have ok (a) (h : S a) : Ok N (C.entry x) := by
    obtain ⟨⟨y,sub⟩,e⟩ := old a h
    refine ⟨y.weight,fun b => sub (base b),?_⟩
    apply (C.floor ht.le (board a) x.F x.W x.data y.weight (y.few ht.le)).2
    unfold S at h
    linarith only [h,e,healthy_nn y.weight,show 0 ≤ c*i by positivity]
  let penalties (a : Grid n J) (y : Result n K) :=
    if Cert T t (C.entry x) a y then loss y.W else 1
  have step : On S 4096 c (fun _ : Grid n J => loss x.W + stageRisk n K +
      c*Engine.stageCost n T K N) penalties := by
    intro w hw supp
    by_cases existsS : ∃ a,S a
    · obtain ⟨a,h⟩ := existsS
      obtain ⟨P,cap,bound⟩ := op.2 hJ ht (C.entry x) (ok a h) w hw
      refine ⟨P,?_⟩
      rw [E_add,E_add]
      apply add_le_add
      · rw [E,E,←sum_mul]
        exact bound
      exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cap b) hc) (hw b))
    have free (a) : w a=0 := by_contra fun y => existsS ⟨a,supp a y⟩
    exact ⟨⟨fun _ _ => ∅,fun _ => ⟨x.F 0,0,x.W⟩,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,
      by simp only [E,free,zero_mul,le_refl]⟩
  apply Quest.then_cost step id
  intro a
  by_cases h : S a
  · right
    refine ⟨h,?_⟩
    obtain ⟨valid,e⟩ := old a h
    intro y j
    dsimp only [id_eq]
    rw [middle,e,extra]
    unfold penalties
    by_cases cert : Cert T t (C.entry x) a y
    · rw [if_pos cert,if_pos ⟨valid,cert⟩,Nat.cast_add]
      exact sub_le_iff_le_add.mpr ((min_le_right _ _).trans (le_of_eq (by ring)))
    rw [if_neg cert,if_neg (fun z => cert z.2)]
    have b := (C.floor ht.le _ _ _ x.data valid.1.weight (valid.1.few ht.le)).1
    linarith only [b,hi,show 0≤c*(i+j:ℝ) by positivity]
  left
  intro y j
  have le := le_of_not_gt h
  apply le_trans _ (le_add_of_le_of_nonneg le (extra_nn hc hi))
  unfold middle
  split;exact min_le_left _ _;exact le_rfl

theorem move2 [NeZero n] (op : Staged n T K) (ht : t<T) (u : Team n)
    (x : C.State t) (i : ℕ) (y : Result n K) (j : ℕ) :
    Quest (R t) (fun a => C.middle u x i a y j)
      (fun a (v : C.State (t+1)) l => C.worth u (board a) v (i+(j+l))) := by
  let S := fun a : Grid n J => C.Valid u (board a) x ∧ Cert T t (C.entry x) a y
  let F := Function.update x.F t y.f
  let Z := Function.update x.Z t y.z
  have hf (b) (hb : b<t) : F b=x.F b := Function.update_of_ne hb.ne _ _
  have hz (b) (hb : b<t) : Z b=x.Z b := Function.update_of_ne hb.ne _ _
  have gain (a) (h : S a) (l) (hl : l ∈ C.team x.data) :
      dev (board a) (F t) l ≤ token T K (t+1) y.W l - token T K t x.W l := by
    simp only [F,Function.update_self]
    exact h.2.2.2.1 _ hl
  have fresh (a) (h : S a) : Seen T K (t+1) H (board a) u F Z y.W := by
    apply (h.1.1.shift hf hz).extend op ht h.2.2.1
    · simpa only [F,Z,Function.update_self] using h.2.1.symm
    exact fun l hl => gain a h l (h.1.2 hl)
  have work := C.move ht F Z x.W y.W x.data S
    (fun a h b hb => (fresh a h).pay _ (Nat.lt_succ_of_le hb)) gain (fun a h => h.2.2.1)
  apply Quest.then_cost work (fun v => ⟨F,Z,y.W,v.val⟩)
  intro a
  by_cases yes : C.middle u x i a y j < 1
  · have h : S a := by
      by_contra h
      rw [middle,if_neg h] at yes
      exact lt_irrefl _ yes
    right
    refine ⟨h,?_⟩
    rw [middle,if_pos h] at yes
    have small := (min_lt_iff.mp yes).resolve_left (lt_irrefl _)
    intro v l
    have valid : C.Valid u (board a) (⟨F,Z,y.W,v.val⟩ : C.State (t+1)) :=
      ⟨fresh a h,Subset.trans h.1.2 v.property⟩
    rw [middle,if_pos h,min_eq_right small.le,worth,if_pos valid,C.stable _ _ _ _ _ hf]
    apply sub_le_iff_le_add.mpr
    apply (min_le_right _ _).trans
    push_cast
    exact le_of_eq (by ring)
  exact Or.inl fun _ _ => (C.worth_le _ _ _ _).trans (le_of_not_gt yes)

#print axioms move2
#print axioms move1
end Channel
end
end Review

