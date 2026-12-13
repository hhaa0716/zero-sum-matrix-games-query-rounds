import Z3Data
namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
open scoped Classical
noncomputable section

variable {n M : ℕ} [NeZero n] {s : ℝ} (P : Param n M s)

abbrev Label (n : ℕ) := Bool × Fin n
abbrev Act (n : ℕ) := Cell n × Bool
abbrev Seed (P : Param n M s) := Fin P.L → Label n

def initial (u : Seed P) (i : Label n) := decide (i.2=0 ∨ i.2.val < n/M ∨ i ∈ Set.range u)
def play (A : Board n) (a : Cell n) : ℝ := realGame A a.1 a.2
def hit (a : Cell n) (i : Label n) : Cell n :=
  if i.1 then (i.2,a.2) else (a.1,i.2)
def gain (A : Board n) (a : Cell n) (i : Label n) : ℝ :=
  if i.1 then play A (hit a i) - play A a else play A a - play A (hit a i)

structure ShowGame (n : ℕ) where
  labels : Label n → View
  f : ℕ → Cell n
  v : ℝ
  t : ℕ
  cost : ℕ

structure Match (P : Param n M s) where
  seed : Seed P
  X : Label n → State
  f : ℕ → Cell n
  v : ℝ
  t : ℕ
  cost : ℕ
  dead : Prop

def see (x : Match P) : ShowGame n :=
  ⟨fun i => (x.X i).seen,x.f,x.v,x.t,x.cost⟩
def beginGame (u : Seed P) : Match P :=
  ⟨u,fun i => init (initial P u i),fun _ => (0,0),0,0,0,False⟩
def active (v : ShowGame n) := univ.filter (fun i => (v.labels i).on=true)
def readset (v : ShowGame n) (a : Act n) :=
  insert a.1 ((if a.2 then univ else active v).image (hit a.1))

def err (x : Match P) := ∑ i, exp (P.l*(x.X i).e)
def neg (x : Match P) := ∑ i, (exp (P.l*(x.X i).d)-1)
def wt (x : Match P) := ∑ i, (x.X i).w
def limit (n M : ℕ) : ℝ := n*(M:ℝ)^2
def mult (t : ℕ) := exp (4*P.l^2/P.p*t)
def charge := 4096*n*P.p*M
def raw (t : ℕ) (x : Match P) :=
  wt P x / limit n M + err P x / (limit n M*mult P t) +
  neg P x / ((M:ℝ)^6*mult P t) + (x.cost:ℝ)/charge P + ((M:ℝ)-t)/(64*M)
def next (A : Board n) (x : Match P) (a : Act n) : Match P :=
  ⟨x.seed,fun i => step P.p P.η P.H (x.X i) (gain A a.1 i) a.2,
    Function.update x.f x.t a.1, x.v + play A a.1,x.t+1,
    x.cost+(readset (see P x) a).card,x.dead ∨ 1 ≤ raw P x.t x⟩

omit [NeZero n] in
theorem play_eq {A B : Board n} {a : Cell n} (h : A a=B a) : play A a=play B a := by
  change ((A a:ℚ):ℝ) = ((B a:ℚ):ℝ)
  rw [h]

omit [NeZero n] in
theorem known (A B : Board n) (x y : Match P) (a : Act n)
    (h : see P x = see P y) (hr : ∀ c ∈ readset (see P x) a, A c = B c) :
    see P (next P A x a) = see P (next P B y a) := by
  have hv := play_eq (hr a.1 (mem_insert_self ..))
  have f : x.f=y.f := congrArg ShowGame.f h
  have v : x.v=y.v := congrArg ShowGame.v h
  have t : x.t=y.t := congrArg ShowGame.t h
  have c : x.cost=y.cost := congrArg ShowGame.cost h
  have X : ∀ i, (x.X i).seen=(y.X i).seen := congrFun (congrArg ShowGame.labels h)
  have e : ∀ i, ((next P A x a).X i).seen = ((next P B y a).X i).seen := by
    intro i
    apply seen_next (X i)
    intro cond
    have z : i ∈ (if a.2 then univ else active (see P x)) := by
      split
      · exact mem_univ _
      · rename_i no
        exact mem_filter.mpr ⟨mem_univ _,cond.resolve_right no⟩
    have u := play_eq (hr (hit a.1 i) (mem_insert_of_mem (mem_image_of_mem _ z)))
    simp only [gain,hv,u]
  change ShowGame.mk _ _ _ _ _ = ShowGame.mk _ _ _ _ _
  rw [funext e]
  simp only [next,h,hv,f,t,c,v]

variable {J : ℕ}
omit [NeZero n] in
theorem cell_bound (A : Grid n J) (h : 0<J) (c : Cell n) : play (board A) c ∈ Set.Icc (0:ℝ) 1 := by
  change 0 ≤ (((A c).val / (J:ℚ):ℚ):ℝ) ∧ (((A c).val / (J:ℚ):ℚ):ℝ) ≤ 1
  push_cast
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (A c).isLt)⟩
omit [NeZero n] in
theorem gain_bound_grid (A : Grid n J) (h : 0<J) (c : Cell n) (i : Label n) :
    |gain (board A) c i| ≤ 1 := by
  have ⟨l,u⟩ := cell_bound A h c
  have ⟨d,e⟩ := cell_bound A h (hit c i)
  unfold gain
  rw [abs_le]
  split <;> constructor <;> linarith

inductive Reach (A : Board n) : ℕ → Match P → Prop where
  | start (u : Seed P) : Reach A 0 (beginGame P u)
  | move {t : ℕ} {x : Match P} (ok : Reach A t x) (d : Act n) :
      Reach A (t+1) (next P A x d)

variable {P} {A : Board n} {t : ℕ} {x : Match P}
theorem Reach.time (r : Reach P A t x) : x.t=t := by
  induction r with
  | start => rfl
  | move _ _ ih => exact congrArg Nat.succ ih

theorem Reach.valid {a : Grid n J} (r : Reach P (board a) t x) (h : 0<J) (i : Label n) :
    Valid P.p P.η P.H (initial P x.seed i) t (x.X i) := by
  induction r with
  | start => exact .init
  | move _ d ih => exact .step ih (gain_bound_grid a h d.1 i) d.2

#print axioms known
#print axioms Reach.valid

end
end Thin

