import Z3Play

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section
variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

def trace (A : Board n) (f : ℕ → Cell n) (i : Label n) : ℕ → State
  | 0 => init false
  | k+1 => step P.p P.η P.H (trace A f i k) (gain A (f k) i) false

omit [NeZero n] in
theorem trace_eq (A : Board n) (f g : ℕ → Cell n) (i : Label n) (t : ℕ)
    (h : ∀ j<t, f j=g j) : trace P A f i t = trace P A g i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,trace,ih (fun j hj => h _ (by omega)),h _ (by omega)]

def heated (x : Match P) := univ.filter fun i => (x.X i).hot = true
def basis (A : Board n) (u : Fin M → Act n) :=
  let f := fun j : ℕ => if h : j<M then (u ⟨j,h⟩).1 else (0,0)
  let k := (univ.filter (fun j : Fin M => (u j).2=true)).card
  univ.filter fun i => (trace P A f i k).hot = true

def Covers (A : Board n) (u : Seed P) :=
  ∀ f, (∀ i ∈ basis P A f, initial P u i = false) → ((basis P A f).card:ℝ) ≤ (M:ℝ)^4
def credit (A : Board n) (t : ℕ) (x : Match P) : ℝ :=
  if Covers P A x.seed ∧ ¬ x.dead then raw P t x else 1
variable {P} {A : Board n} {t : ℕ} {x : Match P}

theorem Reach.path (h : Reach P A t x) (i : Label n) :
    (x.X i).b = (trace P A x.f i t).b ∧ (x.X i).hot = (trace P A x.f i t).hot := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | @move t x ok d ih =>
    have u : ∀ j<t, Function.update x.f x.t d.1 j = x.f j := by
      intro j hj
      rw [Function.update_of_ne (by rw [ok.time];omega)]
    have a := trace_eq P A _ _ i t u
    rw [ok.time] at a
    simp only [next,trace,ok.time,a,Function.update_self,step]
    simp [ih]

theorem Reach.few (h : Reach P A t x) (ht : t ≤ M) (c : Covers P A x.seed)
    (d : ∀ i ∈ heated P x, initial P x.seed i=false) :
    ((heated P x).card:ℝ) ≤ (M:ℝ)^4 := by
  let u : Fin M → Act n := fun j => (x.f j,decide (j.val<t))
  have k : (univ.filter (fun j : Fin M => (u j).2=true)).card = t := by
    let e : Fin t ↪ Fin M := Fin.castLEEmb ht
    have r : (univ.filter (fun j : Fin M => (u j).2=true)) = univ.map e := by
      ext j
      simp only [mem_filter,mem_univ,u,decide_eq_true_eq,true_and,mem_map]
      constructor
      · intro h'
        exact ⟨⟨j.val,h'⟩,Fin.ext rfl⟩
      · rintro ⟨a,rfl⟩
        exact a.isLt
    rw [r,card_map,card_univ,Fintype.card_fin]
  let f := fun j : ℕ => if hh : j<M then (u ⟨j,hh⟩).1 else (0,0)
  have a : ∀ j<t, f j = x.f j := by
    intro j hj
    simp [f,hj.trans_le ht,u]
  have b : heated P x = basis P A u := by
    unfold basis
    rw [k]
    ext i
    simp only [heated,mem_filter,mem_univ,true_and,(h.path i).2]
    rw [trace_eq P A f x.f i t a]
  rw [b] at d ⊢
  exact c u d

theorem Reach.total (h : Reach P A t x) (i : Label n) :
    (x.X i).total = ∑ j ∈ range t, gain A (x.f j) i := by
  induction h with
  | start => simp [beginGame,init]
  | @move t x ok d ih =>
    rw [sum_range_succ]
    simp only [next,total_next,ok.time,Function.update_self,ih]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_lt (mem_range.mp hj))]

#print axioms Reach.total
#print axioms Reach.few
end
end Thin

