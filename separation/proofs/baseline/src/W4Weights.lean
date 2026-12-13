import W4Growth

namespace Thin
open Batch2 Real BinaryReduction.FrontTwoBatch Finset
noncomputable section
variable {n M J t k : ℕ} {s : ℝ} {P : Param n M s}

theorem Valid.off_unit {p η H : ℝ} {a : Bool} {x : State}
    (r : Valid p η H a t x) (ho : x.on = false) : x.w = 1 := by
  cases r with
  | init => rfl
  | @step _ x g _ _ z =>
    have e : x.on = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      rw [on_mono hx] at ho
      contradiction
    simp [Thin.step,e]

theorem enough (P : Param n M s) : n ≤ 2*M*(n/M) := by
  have m : 0 < M := Nat.cast_pos.mp P.mp
  have le : (M:ℝ) ≤ n := le_trans
    (le_self_pow₀ (by linarith [P.m]) (by decide : (6:ℕ) ≠ 0)) P.size
  have mn : M ≤ n := by exact_mod_cast le
  have d : 1 ≤ n / M := (Nat.le_div_iff_mul_le m).mpr (by simpa using mn)
  have e := Nat.mul_le_mul_left M d
  have q := Nat.mod_add_div n M
  have a := Nat.mod_lt n m
  rw [Nat.mul_one] at e
  rw [Nat.mul_assoc,two_mul]
  omega

variable [NeZero n] {x y : Match P} {a : Grid n J}

theorem Reach.live_count (r : Reach P (board a) t x) (h : 0<J) (b : Bool) :
    (n:ℝ) ≤ 2*M*((univ.filter (fun i : Fin n => ((see P x).labels (b,i)).on=true)).card:ℝ) := by
  let e : Fin (n/M) ↪ Fin n := Fin.castLEEmb (Nat.div_le_self _ _)
  have sub : univ.map e ⊆ univ.filter (fun i : Fin n => ((see P x).labels (b,i)).on=true) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    have on : initial P x.seed (b,e j) = true :=
      decide_eq_true (Or.inr (Or.inl j.isLt))
    have v := r.valid h (b,e j)
    rw [on] at v
    exact mem_filter.mpr ⟨mem_univ _,on_initial v⟩
  have card := card_le_card sub
  rw [card_map,card_univ,Fintype.card_fin] at card
  exact_mod_cast (enough P).trans (Nat.mul_le_mul_left (2*M) card)

theorem eligible (U : BlockParam P) {a : Grid n J} (h : 0<J) {x y : Match P}
    (r : Reach P (board a) t x) (r' : Reach P (board a) (t+k) y) (hk : k ≤ U.B)
    (path : Walk P (board a) x k y) :
    let v := see P x
    let v' := see P y
    (∀ i, 1 ≤ (v.labels i).w) ∧
    (∀ i, mass v' i ≤ (v.labels i).w*U.G) ∧
    (∀ i, (v.labels i).on=true → (v.labels i).w ≤ mass v' i * U.G) ∧
    (∀ i, 0 ≤ mass v' i) ∧
    (∀ i, (v.labels i).on=false → (v.labels i).w=1) ∧
    (∀ b : Bool, (n:ℝ) ≤ 2*M*((univ.filter (fun i : Fin n => (v.labels (b,i)).on=true)).card:ℝ)) := by
  have expLe : exp (2*P.η*k) ≤ U.G := by
    rw [U.g,exp_le_exp]
    have := P.he
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)
  have pos (i) := zero_le_one.trans (w_ge (r.valid h i))
  refine ⟨fun i => w_ge (r.valid h i),?_,?_,(r'.mass_pos h).1,
    fun i => (r.valid h i).off_unit,r.live_count h⟩
  · intro i
    unfold mass
    split
    · exact (path.weight h r i).1.trans (mul_le_mul_of_nonneg_left expLe (pos i))
    exact mul_nonneg (pos i) U.g_pos.le
  intro i hi
  obtain ⟨on,low⟩ := (path.weight h r i).2 hi
  change (x.X i).w ≤ (if (y.X i).on then (y.X i).w else 0) * U.G
  rw [if_pos on]
  exact low.trans (mul_le_mul_of_nonneg_left expLe (zero_le_one.trans (w_ge (r'.valid h i))))

#print axioms Reach.live_count
#print axioms eligible
end
end Thin
