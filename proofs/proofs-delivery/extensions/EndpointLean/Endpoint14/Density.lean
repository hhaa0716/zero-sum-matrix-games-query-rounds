import Endpoint14.Phase

namespace Endpoint14.Density

open HiddenPath Phase

def avg {I : Type} [Fintype I] (f : I → ℚ) : ℚ :=
  (∑ i, f i) / Fintype.card I

theorem column_sum {I J : Type} [Fintype I] (B : I → J → Entry) (j : J) (c : Bool) :
    (∑ i : I × Bool, binaryBoard B i (j,c)) = Fintype.card I + ∑ i, (B i j).pay := by
  simp only [binaryBoard, Fintype.sum_prod_type, sum_phases, Finset.sum_add_distrib]
  simp

theorem row_sum {I J : Type} [Fintype J] (B : I → J → Entry) (i : I) (r : Bool) :
    (∑ j : J × Bool, binaryBoard B (i,r) j) = Fintype.card J + ∑ j, (B i j).pay := by
  calc
    _ = ∑ j : J × Bool, binaryBoard (fun j i => B i j) j (i,r) := by
      apply Finset.sum_congr rfl
      intro j _
      exact symmetric _ _ _
    _ = _ := column_sum (fun j i => B i j) i r

theorem column_density {I J : Type} [Fintype I] [Nonempty I]
    (B : I → J → Entry) (j : J) (c : Bool) :
    avg (fun i => binaryBoard B i (j,c)) = (1 + avg (fun i => (B i j).pay)) / 2 := by
  have hn : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, column_sum, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem row_density {I J : Type} [Fintype J] [Nonempty J]
    (B : I → J → Entry) (i : I) (r : Bool) :
    avg (fun j => binaryBoard B (i,r) j) = (1 + avg (fun j => (B i j).pay)) / 2 := by
  have hn : (Fintype.card J : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, row_sum, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem signed_sum_bound {I : Type} [Fintype I] (f : I → Entry) :
    |∑ i, (f i).pay| ≤ (∑ i : I, if f i = .zero then 0 else (1 : ℚ)) := by
  calc
    _ ≤ ∑ i, |(f i).pay| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : f i <;> norm_num [Entry.pay] <;> decide

/-- Uniform bound for a column with at most k signed entries, independently
of their signs and of the number of columns of the matrix. -/
theorem sparse_column_density {I J : Type} [Fintype I] [Nonempty I]
    (B : I → J → Entry) (j : J) (c : Bool) (k : ℚ)
    (sparse : (∑ i, if B i j = .zero then 0 else (1 : ℚ)) ≤ k) :
    |avg (fun i => binaryBoard B i (j,c)) - 1/2| ≤ k / (2 * Fintype.card I) := by
  have hn : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have b := (signed_sum_bound (fun i => B i j)).trans sparse
  rw [column_density]
  unfold avg
  rw [show (1 + (∑ i, (B i j).pay) / (Fintype.card I : ℚ)) / 2 - 1/2 =
      (∑ i, (B i j).pay) / (2 * Fintype.card I) by ring]
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hn)]
  exact div_le_div_of_nonneg_right b (by positivity)

theorem sparse_row_density {I J : Type} [Fintype J] [Nonempty J]
    (B : I → J → Entry) (i : I) (r : Bool) (k : ℚ)
    (sparse : (∑ j, if B i j = .zero then 0 else (1 : ℚ)) ≤ k) :
    |avg (fun j => binaryBoard B (i,r) j) - 1/2| ≤ k / (2 * Fintype.card J) := by
  let Bt : J → I → Entry := fun j i => B i j
  have h := sparse_column_density Bt i r k sparse
  rw [row_density, ← column_density Bt i r]
  exact h

/-- The public common density interval encloses the real game value, already
before seeing a single query. Only the lower column and upper row bounds
are needed for this inference. -/
theorem value_enclosed {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℚ) {v lo hi : ℚ} (cert : HasValue A v)
    (hlo : ∀ j, lo ≤ avg (fun i => A i j)) (hhi : ∀ i, avg (A i) ≤ hi) :
    lo ≤ v ∧ v ≤ hi := by
  obtain ⟨p,q,hp,hq⟩ := cert
  have sum_lower : ∀ i, payoff q (A i) ≤ v := hq
  have sum_upper : ∀ j, v ≤ payoff p (fun i => A i j) := hp
  have hI : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hJ : (0:ℚ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (mul_le_mul_iff_right₀ hI).mp
    calc
      _ = ∑ j, q.weight j * (Fintype.card I * lo) := by rw [← Finset.sum_mul, q.total, one_mul]
      _ ≤ ∑ j, q.weight j * ∑ i, A i j := by
        gcongr with j
        · exact q.nonneg _
        · simpa [mul_comm] using (le_div_iff₀ hI).mp (hlo j)
      _ = ∑ i, payoff q (A i) := by simp only [payoff, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _ : I, v := Finset.sum_le_sum (fun i _ => sum_lower i)
      _ = _ := by simp
  · apply (mul_le_mul_iff_right₀ hJ).mp
    calc
      _ = ∑ _ : J, v := by simp
      _ ≤ ∑ j, payoff p (fun i => A i j) := Finset.sum_le_sum (fun j _ => sum_upper j)
      _ = ∑ i, p.weight i * ∑ j, A i j := by simp only [payoff, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ i, p.weight i * (Fintype.card J * hi) := by
        gcongr with i
        · exact p.nonneg _
        · simpa [mul_comm] using (div_le_iff₀ hJ).mp (hhi i)
      _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]

theorem midpoint_zero_query {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℚ) {v lo hi ε : ℚ} (cert : HasValue A v)
    (hlo : ∀ j, lo ≤ avg (fun i => A i j)) (hhi : ∀ i, avg (A i) ≤ hi)
    (width : hi-lo ≤ 2*ε) : |(lo+hi)/2 - v| ≤ ε := by
  obtain ⟨L,U⟩ := value_enclosed A cert hlo hhi
  rw [abs_le]
  constructor <;> linarith

end Endpoint14.Density
