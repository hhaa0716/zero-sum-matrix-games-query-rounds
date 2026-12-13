import J5Tree
namespace Review.Engine.Paired.Direct
open Batch2 Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
abbrev Requests (n : ℕ) := Board n → ℕ → Finset (Cell n)
variable {n J T L k : ℕ} {u v : Requests n} {a b : Board n}
def agree (Q : Requests n) (a b : Board n) (k : ℕ) :=
  ∀ j<k, ∀ c∈Q a j,a c=b c
def causal (Q : Requests n) (k : ℕ) :=
  ∀ j<k, ∀ a b,agree Q a b j → Q a j=Q b j
def paid (Q : Requests n) (a : Board n) (k : ℕ) := ∑ j∈range k,(Q a j).card

def splice (u v : Requests n) (T : ℕ) : Requests n :=
  fun a j => if j < T then u a j else v a (j-T)

theorem splice_left (h : k ≤ T) (e : agree (splice u v T) a b k) : agree u a b k := by
  intro j hj c hc
  apply e j hj c
  rwa [splice,if_pos (hj.trans_le h)]

theorem splice_old (e : agree (splice u v T) a b (T+k)) : agree u a b T :=
  splice_left (v:=v) le_rfl (fun j hj => e j (by omega))

theorem splice_at (u v : Requests n) (a : Board n) (T k : ℕ) :
    splice u v T a (T+k) = v a k := by simp [splice]

theorem splice_rest (e : agree (splice u v T) a b (T+k)) : agree v a b k := by
  intro j hj c hc
  apply e (T+j) (by omega) c
  rwa [splice_at]

theorem splice_paid (u v : Requests n) (a : Board n) (T k : ℕ) :
    paid (splice u v T) a (T+k) = paid u a T + paid v a k := by
  rw [paid,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [splice,if_pos (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    rw [splice_at]

theorem splice_causal (old : causal u T)
    (step : ∀ i < L, ∀ a b, agree u a b T → agree v a b i → v a i = v b i) :
    causal (splice u v T) (T+L) := by
  intro i hi a b e
  by_cases h : i < T
  · rw [splice,if_pos h,splice,if_pos h]
    exact old i h a b (splice_left h.le e)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [splice_at,splice_at]
  exact step k (by omega) a b (splice_old e) (splice_rest e)


variable {r t M K : ℕ} {X Y : Type}
structure Plan (n r : ℕ) (X : Type) where
  ask : Requests n
  out : Board n → X
  step : causal ask r
  obs : ∀ a b, agree ask a b r → out a = out b

def Plan.bind (P : Plan n r X) (F : X → Plan n t Y) : Plan n (r+t) Y where
  ask := splice P.ask (fun a => (F (P.out a)).ask a) r
  out := fun a => (F (P.out a)).out a
  step := by
    apply splice_causal P.step
    intro i hi a b old rest
    rw [← P.obs a b old]
    exact (F (P.out a)).step i hi a b rest
  obs := by
    intro a b e
    rw [← P.obs a b (splice_old e)]
    exact (F (P.out a)).obs a b (splice_rest e)


def still (r : ℕ) (x : X) : Plan n r X :=
  ⟨fun _ _ => ∅,fun _ => x,fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩

def snapAsk (P : Review.Plan n J r X) : Requests n := fun A => P.ask (grid J A)
theorem snapObs (P : Review.Plan n J r X) (A B : Board n) (h : agree (snapAsk P) A B k) :
    Thin.agree P.ask (grid J A) (grid J B) k := by
  intro i hi c hc
  have e := h i hi c hc
  simp only [board,grid,e]
def lift (P : Review.Plan n J r X) : Plan n r X :=
  ⟨snapAsk P,fun A => P.out (grid J A),fun i hi _ _ h => P.step i hi _ _ (snapObs P _ _ h),
    fun _ _ h => P.obs _ _ (snapObs P _ _ h)⟩

def pay (f : Path n K) : Plan n 1 (Fin K → ℚ) :=
  ⟨fun _ _ => univ.image f,fun A => A ∘ f,fun _ _ _ _ _ => rfl,
    fun _ _ h => funext fun j => h 0 (by decide) _ (mem_image_of_mem _ (mem_univ j))⟩

theorem pay_bill (f : Path n K) (A : Board n) :
    (paid (pay f).ask A 1:ℝ) ≤ K := by
  simp only [pay,paid,sum_range_one]
  exact Nat.cast_le.mpr (card_image_le.trans (by simp))

theorem bind_bill (P : Plan n r X) (F : X → Plan n t Y) (A : Board n) :
    (paid (P.bind F).ask A (r+t):ℝ) =
      (paid P.ask A r:ℝ)+(paid (F (P.out A)).ask A t:ℝ) := by
  simp only [Plan.bind,splice_paid,Nat.cast_add]
  rfl

#print axioms bind_bill
#print axioms pay_bill
end
end Review.Engine.Paired.Direct