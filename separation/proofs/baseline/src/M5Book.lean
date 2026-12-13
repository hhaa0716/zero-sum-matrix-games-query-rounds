import M5Cut

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

structure Page (n K : ℕ) where
  F : ℕ → Path n K
  Z : ℕ → ℝ
  I : Input n
  v : Board n → Vector n
  r : Label n → ℝ

def fresh (u : Team n) (K : ℕ) [NeZero n] : Page n K :=
  ⟨fun _ _ => (0,0),fun _ => 0,⟨fun _ => 1,u⟩,fun _ _ => ⟨0,0,0⟩,fun _ => 0⟩

def tagged (D : Team n) (x : Page n K) : Team n := D.filter fun i => 1 < x.r i

def append (D : Team n) (t : ℕ) (x : Page n K) (y : Result n K)
    (z : Label n → ℝ) (extra : Team n) : Page n K :=
  let r i := add (x.r i) (z i)
  ⟨Function.update x.F t y.f, Function.update x.Z t y.z,
   ⟨y.W,x.I.S ∪ (D.filter fun i => 1<r i) ∪ extra⟩,
   fun A i => update (x.v A i) (dev A y.f i) (z i),r⟩

def Trusted (t : ℕ) (A : Board n) (x : Page n K) (i : Label n) :=
  let v := x.v A i
  v.r = x.r i ∧ 0≤v.r ∧ v.z=tally A x.F i 0 t ∧
    ∃ j k : ℕ, j ≤ k ∧ k ≤ t ∧ (v.r ≤ 1 → k=t) ∧ v.b=tally A x.F i j k

structure History (T t : ℕ) (H : ℝ) (D u : Team n) (A : Board n) (x : Page n K) : Prop where
  seen : Seen T K t H A u x.F x.Z x.I.W
  keep : u ⊆ x.I.S
  latch : tagged D x ⊆ x.I.S
  data : ∀ i ∈ D, Trusted t A x i
  limit : ∀ i ∈ D, (x.v A i).z ≤ 5+token T K t x.I.W i
  past : ∀ i ∈ D, ∀ j ≤ t, tally A x.F i 0 j < 6

variable {D u : Team n} {A : Board n} {x : Page n K}
theorem Trusted.next (y : Result n K) (z : Label n → ℝ) (extra : Team n) {i : Label n}
    (v : Trusted t A x i) : Trusted (t+1) A (append D t x y z extra) i := by
  let F := Function.update x.F t y.f
  have eq (j k : ℕ) (h : k≤t) : tally A F i j k=tally A x.F i j k := by
    apply sum_congr rfl
    intro l hl
    unfold F
    rw [Function.update_of_ne ((mem_Ico.mp hl).2.trans_le h).ne]
  have ne (j : ℕ) (h : j≤t) :
      tally A F i j (t+1) = tally A x.F i j t + dev A y.f i := by
    rw [tally_next _ _ _ h,eq _ _ le_rfl];simp [F]
  obtain ⟨a,b,c,j,k,le,lt,et,d⟩ := v
  simp only [Trusted,append,update]
  refine ⟨by rw [a],?_,?_,?_⟩
  · unfold add;split
    · exact b
    · exact le_max_left _ _
  · rw [c];exact (ne 0 (Nat.zero_le _)).symm
  · by_cases h : 1 < (x.v A i).r
    · refine ⟨j,k,le,by omega,?_,?_⟩
      · simp [add,h]
      · rw [if_pos h,d];exact (eq j k lt).symm
    · rw [if_neg h, d, et (le_of_not_gt h)]
      rcases max_choice (0:ℝ) (tally A x.F i j t+dev A y.f i) with w|w
      · exact ⟨t+1,t+1,le_rfl,le_rfl,fun _ => rfl,by rw [w];simp [tally]⟩
      · exact ⟨j,t+1,by omega,le_rfl,fun _ => rfl,by rw [w];exact (ne j (le.trans lt)).symm⟩

theorem History.few (h : History T t H D u A x) (ht : t ≤ T) :
    ((D.filter fun i => 1/4 < (x.v A i).b).card:ℝ) ≤ H ∧
    ((watch D (x.v A)).card:ℝ) ≤ H := by
  constructor <;> apply le_trans _ (h.seen.few ht) <;> apply Nat.cast_le.mpr <;> apply card_le_card
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨j,k,l,r,_,e⟩ := (h.data i a).2.2.2
    exact mem_filter.mpr ⟨mem_univ _,j,k,l,r,b.trans_eq e⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have e := (h.data i a).2.2.1
    exact mem_filter.mpr ⟨mem_univ _,0,t,Nat.zero_le _,le_rfl,
      (by norm_num : (1:ℝ)/4<1).trans (b.trans_eq e)⟩

def fee (W H : ℝ) (T t : ℕ) (D : Team n) (A : Board n) (x : Page n K) :=
  energy W H (samples W T) t D (x.v A)

theorem History.protect [NeZero n] (h : History T t H D u A x) (ht : t≤T)
    (hw : 1<W) (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (cheap : fee W H T t D A x < 1) :
    ((tagged D x).card:ℝ) ≤ H+n/W^2 ∧
    ∀ i ∈ D, (x.v A i).r ≤ 1 → (x.v A i).z ≤ 4 := by
  have e : tagged D x = admitSet D (x.v A) :=
    filter_congr fun i hi => by rw [(h.data i hi).1]
  rw [e]
  exact safeguards hw hh hu hp ht cheap (h.few ht).1

#print axioms Trusted.next
#print axioms History.protect
end
end Review.Scan
