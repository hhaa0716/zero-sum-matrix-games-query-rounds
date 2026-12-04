import FrontMass
import ColumnSampling

/-! A nested two-scale decomposition of any probability vector after both samples
have been observed. The two original cap tails bound the mass left outside
the complete lines and outside the union of the large and small pools. -/
namespace Paper01.FrontCover
open Paper01.Upper.DenseTransfer Finset
open scoped Classical

variable {I J : Type*} [Fintype J]

private theorem gap_min (q c : ℝ) : q - min q c = max (q-c) 0 := by
  by_cases h : q ≤ c
  · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  · have h' := le_of_not_ge h
    simp [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]

/-- Two simultaneous cover events can be used on the same, adaptively
selected strategy. Each payoff coordinate moves by at most twice the
single-cover tolerance. -/
theorem two_scale (A : I → J → ℝ) (S L : Set J) (capS capL q : J → ℝ)
    (δ : ℝ) (hq : Simplex q) (hcap : ∀ j, 0 ≤ capS j ∧ capS j ≤ capL j)
    (hS : ColumnCover A S capS δ) (hL : ColumnCover A L capL δ) :
    ∃ z : J → ℝ, Simplex z ∧ outside z S ≤ tailMass q capS ∧
      outside z (S ∪ L) ≤ tailMass q capL ∧
      ∀ i, |dot z (A i) - dot q (A i)| ≤ 2*δ := by
  classical
  let bulk (j : J) := min (q j) (capS j)
  let wide (j : J) := min (q j) (capL j)
  let middle (j : J) := wide j - bulk j
  let rest (j : J) := q j - wide j
  have hb (j : J) : 0 ≤ bulk j := le_min (hq.1 j) (hcap j).1
  have hbw (j : J) : bulk j ≤ wide j := min_le_min_left _ (hcap j).2
  have hm (j : J) : 0 ≤ middle j := sub_nonneg.mpr (hbw j)
  have hr (j : J) : 0 ≤ rest j := sub_nonneg.mpr (min_le_left _ _)
  have split (j : J) : bulk j + middle j + rest j = q j := by
    dsimp only [middle,rest]; ring
  have bmass : (∑ j, bulk j) ≤ 1 := hq.2 ▸ sum_le_sum (fun j _ => min_le_left _ _)
  have mmass : (∑ j, middle j) ≤ 1 := by
    rw [←hq.2]
    exact sum_le_sum fun j _ => by linarith only [hb j, hr j, split j]
  obtain ⟨b', bp, bs, bm, ba⟩ := hS bulk (fun j => ⟨hb j,min_le_right _ _⟩) bmass
  obtain ⟨m', mp, ms, mm, ma⟩ := hL middle (fun j => ⟨hm j,
    (sub_le_self _ (hb j)).trans (min_le_right _ _)⟩) mmass
  let z (j : J) := b' j + m' j + rest j
  have mtail (j : J) : middle j + rest j = max (q j-capS j) 0 := by
    rw [←gap_min]
    change (wide j - bulk j) + (q j - wide j) = q j - bulk j
    ring
  refine ⟨z, ⟨fun j => add_nonneg (add_nonneg (bp j) (mp j)) (hr j), ?_⟩, ?_, ?_, ?_⟩
  · simp only [z, sum_add_distrib, bm, mm]
    rw [←sum_add_distrib, ←sum_add_distrib]
    simpa only [split] using hq.2
  · unfold outside
    calc
      _ = ∑ j ∈ univ.filter (fun j => j ∉ S), (m' j + rest j) := by
        apply sum_congr rfl
        intro j hj
        simp only [z,bs j (mem_filter.mp hj).2,zero_add]
      _ ≤ ∑ j, (m' j + rest j) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => add_nonneg (mp j) (hr j))
      _ = tailMass q capS := by
        rw [sum_add_distrib,mm,←sum_add_distrib]
        simp only [tailMass,mtail]
  · unfold outside
    calc
      _ = ∑ j ∈ univ.filter (fun j => j ∉ S ∪ L), rest j := by
        simp only [Finset.sum_filter]
        apply sum_congr rfl
        intro j hj
        by_cases h : j ∉ S ∪ L
        · simp only [if_pos h, z, bs j (fun h' => h (Or.inl h')),
            ms j (fun h' => h (Or.inr h')), zero_add]
        · simp only [if_neg h]
      _ ≤ ∑ j, rest j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => hr j)
      _ = tailMass q capL := by simp only [rest,wide,tailMass,gap_min]
  · intro i
    have orig : dot bulk (A i) + dot middle (A i) + dot rest (A i) = dot q (A i) := by
      rw [←dot_add_weights, ←dot_add_weights]
      simp only [split]
    have fitted : dot z (A i) = dot b' (A i) + dot m' (A i) + dot rest (A i) := by
      change dot (fun j => (b' j + m' j) + rest j) (A i) = _
      rw [dot_add_weights,dot_add_weights]
    rw [fitted,←orig,abs_le]
    obtain ⟨b1,b2⟩ := abs_le.mp (ba i)
    obtain ⟨m1,m2⟩ := abs_le.mp (ma i)
    constructor <;> linarith

end Paper01.FrontCover
