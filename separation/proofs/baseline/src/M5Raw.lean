import M5Designated
import M5Compile

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable {A : Board n} {a : Grid n J} {u D : Team n} {x : Page n K}

theorem dev_transfer (hA : ∀ c,A c∈Set.Icc (0:ℚ) 1)
    (hj : 0<J) (hk : 0<K) (f : Path n K) (i : Label n) :
    dev A f i ≤ dev (board (grid J A)) f i+1/J := by
  let B := board (grid J A)
  have b (c : Cell n) : play B c ≤ play A c ∧ play A c ≤ play B c + 1/J :=
    approx hj hA _ _
  have c : center B f ≤ center A f := E_mono (uniform_prob hk) fun j => (b (f j)).1
  have d : center A f ≤ center B f+1/J := by
    have e := E_mono (uniform_prob hk) (fun j => (b (f j)).2)
    rw [E_add,E_const (uniform_prob hk)] at e
    exact e
  obtain ⟨k,i⟩ := i
  cases k
  · rw [col_dev hk,col_dev hk]
    have g : E (uniform K) (fun t => realGame B (f t).1 i) ≤
        E (uniform K) (fun t => realGame A (f t).1 i) :=
      E_mono (uniform_prob hk) (fun j => (b ((f j).1,i)).1)
    unfold B at *
    linarith
  · rw [row_dev,row_dev]
    have e := E_mono (uniform_prob hk) (fun j => (b (i,(f j).2)).2)
    rw [E_add,E_const (uniform_prob hk)] at e
    have g : E (uniform K) (fun t => realGame A i (f t).2) ≤
        E (uniform K) (fun t => realGame B i (f t).2)+1/J := e
    unfold B at *
    linarith

theorem before (hk : 0<K) (hp : 0<T) (hA : ∀ c,A c∈Set.Icc (0:ℚ) 1)
    (h : History T t H D u (board (grid T A)) x) (ht : t≤T) :
    ∀ i∈D,∀ j≤t, tally A x.F i 0 j < 8 := by
  intro i hi j hj
  have le (k : ℕ) := dev_transfer hA hp hk (x.F k) i
  have v := sum_le_sum (s:=Ico 0 j) fun k _ => le k
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul] at v
  have g : (j:ℝ)*(1/T) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast hj.trans ht
  exact v.trans_lt (show tally (board (grid T A)) x.F i 0 j + j*(1/(T:ℝ))<8 by
    linarith [h.past i hi j hj])

variable [NeZero n]
theorem Legal.nested {P : Policy n J K} (h : Legal P T N D u a t x) :
    ∀ j<t, ∃ y : Page n K, Legal P T N D u a j y ∧ tagged D y ⊆ tagged D x ∧
      y.I.S ⊆ x.I.S ∧ (∀ l<j, y.F l=x.F l) ∧ y.I.S.card≤N := by
  induction h with
  | first => intro j hj;omega
  | @go j v old fit y z c ih =>
    let y' := append D j v y z ((P.more j v y z).out a)
    have in1 : tagged D v ⊆ tagged D y' := by
      intro i hi
      obtain ⟨m,r⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨m,by simp only [y',append,add,if_pos r];exact r⟩
    have in2 : v.I.S ⊆ y'.I.S := fun _ hi => mem_union_left _ (mem_union_left _ hi)
    have eq (l : ℕ) (hl : l<j) : v.F l=y'.F l := (Function.update_of_ne hl.ne _ _).symm
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · obtain ⟨x,hx,b,d,g,f⟩ := ih k lt
      exact ⟨x,hx,Subset.trans b in1,Subset.trans d in2,
        fun l hl => (g l hl).trans (eq l (hl.trans lt)),f⟩
    · exact ⟨v,old,in1,in2,eq,fit⟩

#print axioms Legal.nested
#print axioms before
end
end Review.Scan
