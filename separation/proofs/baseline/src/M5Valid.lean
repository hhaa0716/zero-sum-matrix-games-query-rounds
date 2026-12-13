import M5Book

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable {D u : Team n} {A : Board n} {x : Page n K} {a : Grid n J} [NeZero n]

theorem History.advance (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T)
    (hj : 0<J) (hk : 0<K) (ht : t<T)
    (op : Staged n T K) (h : History T t H D u (board a) x)
    (cheap : fee W H T t D (board a) x < 1)
    {y : Result n K} (win : Cert T t x.I a y) (z : Label n → ℝ) (extra : Team n) :
    History T (t+1) H D u (board a) (append D t x y z extra) := by
  let F := Function.update x.F t y.f
  let Z := Function.update x.Z t y.z
  have eq (j : ℕ) (l : j<t) : F j=x.F j := Function.update_of_ne l.ne _ _
  have g := h.seen.shift eq (Z':=Z) (fun j hj => Function.update_of_ne hj.ne _ _)
  have ne : Seen T K (t+1) H (board a) u F Z y.W :=
    g.extend op ht win.2.1 (by simp [F,Z,win.1]) (by
      intro i hi
      simpa only [F,Function.update_self] using win.2.2.1 i (h.keep hi))
  have inc (i) (hi : i ∈ D) : (update (x.v (board a) i) (dev (board a) y.f i) (z i)).z ≤
      5+token T K (t+1) y.W i := by
    dsimp only [update]
    by_cases hx : 1 < (x.v (board a) i).r
    · have m : i ∈ x.I.S := h.latch (mem_filter.mpr
        ⟨hi,hx.trans_eq (h.data i hi).1⟩)
      linarith only [win.2.2.1 i m,h.limit i hi]
    · have b := (h.protect ht.le hw hh hu hp cheap).2 i hi (le_of_not_gt hx)
      linarith only [b, dev_le hj hk a y.f i,(op.1 _ ht y.W win.2.1 i).1]
  let y' := append D t x y z extra
  have data (i) (hi : i∈D) : Trusted (t+1) (board a) y' i :=
    (h.data i hi).next y z extra
  refine ⟨ne,fun i hi => mem_union_left _ (mem_union_left _ (h.keep hi)),
    fun i hi => mem_union_left _ (mem_union_right _ hi),data,inc,?_⟩
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le hj with lj|rfl
  · have eq0 : tally (board a) F i 0 j = tally (board a) x.F i 0 j := by
      exact sum_congr rfl fun k hk => by rw [eq k ((mem_Ico.mp hk).2.trans_le
        (Nat.le_of_lt_succ lj))]
    rw [show (append D t x y z extra).F=F from rfl,eq0]
    exact h.past i hi j (Nat.le_of_lt_succ lj)
  · have e := (data i hi).2.2.1
    change tally (board a) y'.F i 0 (t+1) < 6
    rw [← e]
    exact (inc i hi).trans_lt (by linarith only [(op.1 _ ht y.W win.2.1 i).2])

theorem start (op : Staged n T K) (hn : 2≤n) (cover : Cover T K H A u) :
    History T 0 H D u A (fresh u K) := by
  have h : Healthy (fun _ : Label n => 1) := by
    refine ⟨fun _ => le_rfl,?_⟩
    have p : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have np : 0 < (n:ℝ) := by positivity
    simp only [Engine.loss,sum_const,card_univ,Label,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one]
    rw [div_lt_one (by positivity)]
    have v : (2:ℝ)^3≤(n:ℝ)^3 := pow_le_pow_left₀ (by norm_num) p 3
    nlinarith [mul_le_mul_of_nonneg_right v np.le]
  have f i := (op.1 0 (Nat.zero_le _) _ h i).1
  refine ⟨⟨cover,h,fun _ l => False.elim (by omega),?_,?_⟩,subset_rfl,?_,?_,?_,?_⟩
  · intro i _ j hj
    obtain rfl : j=0 := by omega
    simpa [tally,fresh] using f i
  · intro i _ j k _ _
    obtain rfl : k=0 := by omega
    obtain rfl : j=0 := by omega
    simp [tally]
  · intro i hi;exact False.elim ((by norm_num : ¬(1:ℝ)<0) (mem_filter.mp hi).2)
  · exact fun _ _ => ⟨rfl,le_rfl,by simp [tally,fresh],0,0,le_rfl,le_rfl,
      fun _ => rfl,by simp [tally,fresh]⟩
  · intro i _
    exact (f i).trans (le_add_of_nonneg_left (by norm_num))
  · intro i _ j hj
    obtain rfl : j=0 := by omega
    simp [tally]

#print axioms start
#print axioms History.advance
end
end Review.Scan
