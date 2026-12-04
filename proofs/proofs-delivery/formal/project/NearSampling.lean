import NearSamplingRows
import NearSamplingColumns
import NearSamplingAggregate
import NearAnswers
import NearPrefix

/-! The uniform distribution on a pair of full permutations supplies both
the marked rows and all nested column sets. Conditioning only on the key
at the start of the simulated batch leaves a product of row and column
completion spaces. The same full-world sample is used in every round. -/
namespace Paper01.NearSampling
open Finset Lean01.UniformCompletion NearSimulation
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem key_fiber (sizes : ℕ → ℕ) (m : ℕ) (u : World n) :
    univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u) =
      wholeFiber (NearSamplingRows.prefix n ((m+1)/2))
        (NearSamplingColumns.upper (n := n) (sizes (m/2))) u.1 u.2 := by
  ext w
  simp [prefixKey_eq, wholeFiber, NearSamplingRows.prefix, NearSamplingColumns.upper]

/-- A single physical address meets a possible disagreement only when its
row is a still-unseen marked row and its column belongs to the next nested
layer. The query may have been selected from the exposed key. -/
theorem cell_count (r : ℕ) (sizes : ℕ → ℕ) (m : ℕ) (u : World n) (q : Cell n)
    (hrows : (m+1)/2 ≤ r) (hr : r<n) (hnext : sizes (m/2+1) ≤ sizes (m/2))
    (hcap : sizes (m/2) ≤ n) (hpos : 0 < sizes (m/2)) :
    ((univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
        NearOracle.region r sizes w.1 w.2 m q)).card : ℝ) ≤
      (univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u)).card *
        ((r:ℝ)/(n-r:ℕ) * (sizes (m/2+1):ℝ) / (sizes (m/2):ℝ)) := by
  let S := NearSamplingRows.prefix n ((m+1)/2)
  let R := NearSamplingRows.rowRanks n ((m+1)/2) r
  let F := wholeFiber S (NearSamplingColumns.upper (n:=n) (sizes (m/2))) u.1 u.2
  let E := F.filter (fun w => w.1.symm q.1 ∈ R ∧ (w.2.symm q.2).val < sizes (m/2+1))
  have key : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u) = F :=
    key_fiber sizes m u
  have hit : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
        NearOracle.region r sizes w.1 w.2 m q) = E := by
    ext w
    rw [mem_filter]
    simp only [E, ←key,mem_filter,mem_univ,true_and, NearOracle.region,R,
      NearSamplingRows.mem_rowRanks, and_assoc]
  have disjoint (i : Fin n) (hi : i ∈ R) : i ∉ S := by
    exact fun h => (not_lt_of_ge ((NearSamplingRows.mem_rowRanks i).mp hi).1)
      ((NearSamplingRows.mem_prefix i).mp h)
  have hc := NearSamplingColumns.joint_count S R (sizes (m/2)) (sizes (m/2+1))
    hcap hnext disjoint u.1 u.2 q
  change E.card * ((n-S.card) * sizes (m/2)) ≤ R.card * sizes (m/2+1) * F.card at hc
  rw [←Nat.mul_assoc] at hc
  have sr : S.card ≤ r := (NearSamplingRows.prefix_card_le n _).trans hrows
  have rr : R.card ≤ r := NearSamplingRows.rowRanks_card ..
  have hn : E.card * (n-r) * sizes (m/2) ≤ r * sizes (m/2+1) * F.card := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left sr n))).trans
      (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rr)))
  have hreal : (E.card:ℝ) * (n-r:ℕ) * sizes (m/2) ≤ (r:ℝ)*sizes (m/2+1)*F.card := by
    exact_mod_cast hn
  rw [hit,key]
  have hd : 0 < ((n-r:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have ht : 0 < (sizes (m/2):ℝ) := by exact_mod_cast hpos
  calc
    _ ≤ ((r:ℝ)*sizes (m/2+1)*F.card) / (((n-r:ℕ):ℝ)*sizes (m/2)) := by
      apply (le_div_iff₀ (mul_pos hd ht)).mpr
      simpa [mul_assoc] using hreal
    _ = _ := by ring

/-- On the terminal fiber even the ordered labels outside the last
surviving layer are disclosed; the remaining terminal coordinate still
obeys the uniform heavy-coordinate bound. -/
theorem terminal_count (sizes : ℕ → ℕ) (m : ℕ) (u : World n) (p : Fin n)
    (hcap : sizes (m/2) ≤ n) (hp : p.val < sizes (m/2))
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (hs : ∑ j, y j = 1) (c : ℝ) (hc : 0<c) :
    ((univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
      c ≤ y (w.2 p))).card : ℝ) * (c * sizes (m/2)) ≤
      (univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u)).card := by
  let S := NearSamplingRows.prefix n ((m+1)/2)
  let F := wholeFiber S (NearSamplingColumns.upper (n:=n) (sizes (m/2))) u.1 u.2
  have key : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u) = F :=
    key_fiber sizes m u
  have hit : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
      c ≤ y (w.2 p)) = F.filter (fun w => c ≤ y (w.2 p)) := by
    ext w
    simp only [←key,mem_filter,mem_univ,true_and]
  rw [hit,key]
  exact NearSamplingColumns.terminal_heavy S _ hcap u.1 u.2 p hp y hy hs c hc

/-- Averaged over all hidden worlds, including all prior answers of the
simulator. This applies to any output column strategy on its transcript. -/
theorem terminal_world_count (r : ℕ) (sizes : ℕ → ℕ) (hr : 0 < r) (hn : 0<n)
    (hcap : sizes (r-1) ≤ n) (hpos : 0 < sizes (r-1))
    (simCol : World n → Fin n → ℝ) (hy : ∀ w j, 0 ≤ simCol w j)
    (hs : ∀ w, ∑ j, simCol w j = 1)
    (stable : ∀ w u, prefixKey sizes (2*r-1) w = prefixKey sizes (2*r-1) u →
      simCol w = simCol u) (c : ℝ) (hc : 0 < c) :
    ((univ.filter (fun w : World n => c ≤ simCol w (w.2 ⟨0,hn⟩))).card : ℝ) ≤
      1/(c*(sizes (r-1):ℝ))*Fintype.card (World n) := by
  let m := 2*r-1
  have mid : m/2 = r-1 := by dsimp [m]; omega
  apply keyed_count (prefixKey sizes m)
  intro u
  have fixed : univ.filter (fun w : World n => prefixKey sizes m w = prefixKey sizes m u ∧
      c ≤ simCol w (w.2 ⟨0,hn⟩)) = univ.filter (fun w : World n =>
      prefixKey sizes m w = prefixKey sizes m u ∧ c ≤ simCol u (w.2 ⟨0,hn⟩)) := by
    ext w
    simp only [mem_filter,mem_univ,true_and]
    exact and_congr_right fun h => by rw [stable w u h]
  have f := terminal_count sizes m u ⟨0,hn⟩ (by simpa only [mid] using hcap)
    (by simpa only [mid] using hpos)
    (simCol u) (hy u) (hs u) c hc
  rw [mid] at f
  rw [fixed, mul_one_div]
  exact (le_div_iff₀ (mul_pos hc (by exact_mod_cast hpos))).mpr f

#print axioms cell_count
#print axioms terminal_world_count
end
end Paper01.NearSampling
