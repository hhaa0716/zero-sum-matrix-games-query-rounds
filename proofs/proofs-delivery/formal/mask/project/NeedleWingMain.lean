import NeedleSharp
import NeedleWing
import GapMaskLocalValueMain

/-! The same deterministic two-batch estimator and randomized one-batch
estimator apply to every strong or weak member of the constant-complement family. -/
namespace Paper01.NeedleWingMain
open GapMaskLocalValueMain GapMaskLocalValueBoard MeasureTheory Adaptive
open Upper.SparseMatching
noncomputable section
open scoped Classical
variable {n H : ℕ}

abbrev rows (L : Layout n H) := (L.P 0).toFinset
abbrev cols (L : Layout n H) := (L.Q (Fin.last H)).toFinsetᶜ
abbrev core (L : Layout n H) := L.Q (Fin.last H)
abbrev test (L : Layout n H) := NeedleSharp.ask (rows L) (cols L)
abbrev report (L : Layout n H) := NeedleSharp.out (rows L) (cols L) (beta L)

theorem expected_upper (L : Layout n H) (i j : Fin n) (hi : i ∈ L.P 0)
    (hj : j ∉ core L) (A : NeedleSharp.Board n)
    (member : A = strong (core L) i ∨ A = weak (core L) i j) :
    Performance NeedleSharp.law (test L) 1 (Function.curry A) ((wingSize L : ℝ)/3)
      {w | report L w (NeedleSharp.tr (rows L) (cols L) A w) = value L A} ∧
    (∫ w, (queryCount (NeedleSharp.tr (rows L) (cols L) A w) : ℝ) ∂NeedleSharp.law) =
      (wingSize L : ℝ)/3 := by
  have card : ((rows L).card:ℝ) * (cols L).card = (wingSize L : ℝ) := by
    rw [← wing_card]; simp [wing,rows,cols]
  have data := NeedleSharp.exact_one (rows L) (cols L) A (beta L)
  simp only [card] at data
  have hir : i ∈ rows L := by simpa [rows] using hi
  have hjc : j ∈ cols L := by simpa [cols,core] using hj
  obtain ⟨anchor,ha⟩ := L.colNonempty
  have val : (if ∀ c ∈ cols L, ∃ r ∈ rows L, A (r,c) = 1 then (1:ℝ) else 1-beta L) =
      value L A := by
    rcases member with rfl|rfl
    · have all : ∀ c ∈ cols L, ∃ r ∈ rows L, strong (core L) i (r,c) = 1 :=
        fun c _ => ⟨i,hir,by simp [strong]⟩
      rw [if_pos all]
      exact (strong_w L.monP L.monQ hi ha (fun k => L.betaNonneg.trans (L.betaLeast k)) _).symm
    · have bad : ¬∀ c ∈ cols L, ∃ r ∈ rows L, weak (core L) i j (r,c) = 1 := by
        intro all
        obtain ⟨r,_,hr⟩ := all j hjc
        by_cases h : r = i <;> simp [weak,strong,h,hj] at hr
      rw [if_neg bad]
      exact (weak_w L.monP L.monQ hi ha hj L.betaNonneg L.betaLeOne L.betaLeast _).symm
  simp only [val] at data
  exact data

theorem exact_two (L : Layout n H) (a i j : Fin n) (hi : i ∈ L.P 0)
    (hj : j ∉ core L) (ha : a ∉ core L) :
    (∀ A : NeedleTwo.Board n, A = strong (core L) i ∨ A = weak (core L) i j →
      NeedleTwo.decode (beta L) (NeedleTwo.observe (rows L) (cols L) a A 2) = value L A) ∧
    ∀ A : NeedleTwo.Board n, queryCount (NeedleTwo.observe (rows L) (cols L) a A 2) =
      (rows L).card+(cols L).card := by
  have hir : i ∈ rows L := by simpa [rows] using hi
  have hjc : j ∈ cols L := by simpa [cols,core] using hj
  have hac : a ∈ cols L := by simpa [cols,core] using ha
  have both := NeedleWing.two_exterior (rows L) (cols L) a i j (beta L)
    (strong (core L) i) (weak (core L) i j) hac hir hjc (by
      intro r _ c hc
      have outside : c ∉ core L := by simpa [cols,core] using hc
      simp [strong,outside]) (fun c _ => by simp [strong]) (by
      intro r; by_cases h : r=i <;> simp [weak,strong,h,hj])
  refine ⟨?_,both.2.2⟩
  intro A member
  obtain ⟨anchor,h⟩ := L.colNonempty
  rcases member with rfl|rfl
  · exact both.1.trans (strong_w L.monP L.monQ hi h (fun k => L.betaNonneg.trans (L.betaLeast k)) _).symm
  · exact both.2.1.trans (weak_w L.monP L.monQ hi h hj L.betaNonneg L.betaLeOne L.betaLeast _).symm

#print axioms expected_upper
#print axioms exact_two
end
end Paper01.NeedleWingMain
