import J5Rad

namespace J5Hull
open Finset Matched
open scoped Classical
noncomputable section
variable {m t M : ℕ}

variable {I : Type} [Fintype I] [Nonempty I]

def draw (M m t : ℕ) [Nonempty (Slice m t)] := Law.joint (fun _ : Fin M => rand (Slice m t))
abbrev Sample (M m t : ℕ) := Fin M → Slice m t
def plus (w : I → Vec m) (A : Sample M m t) (b : Tape M) :=
  peak fun i => ∑ k, rad (b k) * max (X (w i) (A k)) 0
def bar (b : Tape M) : Tape M := fun i => !(b i)

theorem mirror (f : Tape M → ℝ) :
    (signs M).E (fun b => f (bar b)) = (signs M).E f := by
  have h : Function.Involutive (bar (M:=M)) := by intro b;funext i;simp [bar]
  have e (b : Tape M) : (signs M).wt (bar b) = (signs M).wt b := by
    change (∏ j, (coin (1/2)).wt (bar b j)) = ∏ j, (coin (1/2)).wt (b j)
    apply prod_congr rfl
    intro j _
    change (coin (1/2)).wt (!(b j)) = (coin (1/2)).wt (b j)
    cases b j <;> norm_num [coin]
  have a := Equiv.sum_comp h.toPerm (fun b => (signs M).wt b * f b)
  unfold Law.E
  change (∑ b, (signs M).wt (bar b) * f (bar b)) = ∑ b, (signs M).wt b * f b at a
  simpa only [e] using a

theorem bound (w : I → Vec m) (norm : ∀ i, ∑ j, w i j ^ 2 ≤ 1)
    (A : Sample M m t) (hm : 0 < m) (big : 10^12*m ≤ M) :
    (signs M).E (plus w A) ≤ (M:ℝ)/1000000 :=
  (contract (fun k i => X (w i) (A k))).trans (linear w norm A hm big)

def switch (b : Tape M) (L : Sample M m t × Sample M m t) : Sample M m t × Sample M m t :=
  (fun k => if b k then L.1 k else L.2 k,fun k => if b k then L.2 k else L.1 k)

def gap (w : I → Vec m) (L : Sample M m t × Sample M m t) :=
  peak (fun i => ∑ k, (max (X (w i) (L.2 k)) 0 - max (X (w i) (L.1 k)) 0))

theorem split (w : I → Vec m) (b : Tape M) (L : Sample M m t × Sample M m t) :
    gap w (switch b L) ≤ plus w L.2 b + plus w L.1 (bar b) := by
  apply allPeak
  intro i
  unfold plus
  refine le_trans ?_ (add_le_add (lePeak _ i) (lePeak _ i))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  cases h : b k <;> simp [bar,rad,switch,h]

theorem swapE {α β : Type} [Fintype α] [Fintype β] (p : Law α) (q : Law β) (f : α → β → ℝ) :
    p.E (fun a => q.E (f a)) = q.E (fun b => p.E (fun a => f a b)) := by
  simp only [Law.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

variable [Nonempty (Slice m t)]
local notation "P" => draw M m t

theorem swE (b : Tape M) (f : Sample M m t × Sample M m t → ℝ) :
    (P).E (fun A => (P).E (fun B => f (switch b (A,B)))) =
      (P).E (fun A => (P).E (fun B => f (A,B))) := by
  have h : Function.Involutive (switch (m:=m) (t:=t) b) := by
    rintro ⟨A,B⟩
    apply Prod.ext <;> funext k <;> cases e : b k <;> simp [switch,e]
  let d := ∏ _ : Fin M, (1:ℝ)/(Fintype.card (Slice m t):ℝ)
  have e (A : Sample M m t) : (P).wt A = d := rfl
  have a := Equiv.sum_comp h.toPerm (fun L => d * (d * f L))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at a
  simp only [Law.E,e,mul_sum]
  exact a

theorem symmetrize (w : I → Vec m) (norm : ∀ i, ∑ j, w i j ^ 2 ≤ 1)
    (hm : 0 < m) (big : 10^12*m ≤ M) :
    (P).E (fun A => (P).E (fun B => gap w (A,B))) ≤ 2*M/1000000 := by
  let F (b : Tape M) (A B : Sample M m t) := gap w (switch b (A,B))
  have e (b : Tape M) : (P).E (fun A => (P).E (F b A)) =
      (P).E (fun A => (P).E (fun B => gap w (A,B))) := swE b (gap w)
  have h (A B : Sample M m t) :
      (signs M).E (fun b => F b A B) ≤ 2*M/1000000 := by
    refine ((signs M).mono (fun b => split w b (A,B))).trans ?_
    rw [Law.add,mirror]
    linarith [bound w norm A hm big,bound w norm B hm big]
  have id : (signs M).E (fun b => (P).E (fun A => (P).E (F b A))) =
      (P).E (fun A => (P).E (fun B => gap w (A,B))) := by simp only [e,Law.const]
  rw [← id]
  rw [swapE (signs M) (P) (fun b A => (P).E (F b A))]
  refine le_trans ((P).mono (fun A => ?_)) ((P).const _).le
  rw [swapE (signs M) (P) (fun b => F b A)]
  exact ((P).mono (h A)).trans ((P).const _).le

#print axioms symmetrize
end
end J5Hull