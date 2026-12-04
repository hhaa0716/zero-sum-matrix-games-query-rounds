import FrontCover
import FrontBlind

/-! One round of the two-scale threshold experiment.  Local feasibility
uses just two mass constraints. The historical row and column tests are
used only on the next true centers. -/
namespace Paper01.FrontSurvivor
open Paper01.Upper.DenseTransfer Paper01.FrontCover Paper01.FrontBlind

variable {I J : Type*} [Fintype I] [Fintype J]

def Local {K : Type*} [Fintype K] (S L : Set K) (bs bl : ℝ) (x : K → ℝ) : Prop :=
  Simplex x ∧ outside x S ≤ bs ∧ outside x (S ∪ L) ≤ bl

private theorem outside_nonnegative {K : Type*} [Fintype K] {x : K → ℝ}
    (hx : Simplex x) (S : Set K) : 0 ≤ outside x S :=
  Finset.sum_nonneg (fun k _ => hx.1 k)

theorem local_error {A M : I → J → ℝ} {Sr Lr : Set I} {Sc Lc : Set J}
    {bs bl : ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : Local Sr Lr bs bl x) (hy : Local Sc Lc bs bl y)
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hM : ∀ i j, M i j ∈ Set.Icc 0 1)
    (agree : ∀ i j, visible Sr Sc Lr Lc i j → A i j = M i j) :
    |pay A x y - pay M x y| ≤ 2*bs*bl := by
  have vis : ∀ i j, visible Sr Sc (Sr ∪ Lr) (Sc ∪ Lc) i j → A i j = M i j := by
    intro i j h
    apply agree
    rcases h with hs|hs|⟨hr,hc⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · rcases hr with h|h
      · exact Or.inl h
      · rcases hc with h'|h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨h,h'⟩)
  apply (payoff_error hx.1.1 hy.1.1 Sr Sc (Sr ∪ Lr) (Sc ∪ Lc) hA hM vis).trans
  have hbs := (outside_nonnegative hx.1 Sr).trans hx.2.1
  have hbl := (outside_nonnegative hx.1 (Sr∪Lr)).trans hx.2.2
  have a := mul_le_mul hx.2.1 hy.2.2 (outside_nonnegative hy.1 _) hbs
  have b := mul_le_mul hx.2.2 hy.2.1 (outside_nonnegative hy.1 _) hbl
  linarith only [a, b, mul_comm bl bs]

private theorem average_le {K : Type*} [Fintype K] {x f g : K → ℝ}
    (hx : Simplex x) {c : ℝ} (le : ∀ k, f k ≤ g k+c) :
    dot x f ≤ dot x g+c :=
  (dot_mono hx.1 le).trans_eq (dot_add_const hx g c)

theorem incompatible {A M : I → J → ℝ} {Sr Lr : Set I} {Sc Lc : Set J}
    {bs bl δ e v w : ℝ} {x nextX ex : I → ℝ} {y nextY ey : J → ℝ}
    {capRS capRL : I → ℝ} {capCS capCL : J → ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (hM : ∀ i j, M i j ∈ Set.Icc 0 1)
    (agree : ∀ i j, visible Sr Sc Lr Lc i j → A i j = M i j)
    (hx : Local Sr Lr bs bl x) (hy : Local Sc Lc bs bl y)
    (rowUpper : ∀ z, Local Sr Lr bs bl z → pay M z y ≤ w)
    (colLower : ∀ z, Local Sc Lc bs bl z → w ≤ pay M x z)
    (rowApprox : ∀ j, |dot ex (fun i => A i j)-dot x (fun i => A i j)| ≤ δ)
    (colApprox : ∀ i, |dot ey (A i)-dot y (A i)| ≤ δ)
    (nx : Simplex nextX) (ny : Simplex nextY)
    (rowCut : v+e ≤ pay A nextX ey) (colCut : pay A ex nextY ≤ v-e)
    (rcaps : ∀ i, 0 ≤ capRS i ∧ capRS i ≤ capRL i)
    (ccaps : ∀ j, 0 ≤ capCS j ∧ capCS j ≤ capCL j)
    (rs : ColumnCover (fun j i => A i j) Sr capRS δ)
    (rl : ColumnCover (fun j i => A i j) Lr capRL δ)
    (cs : ColumnCover A Sc capCS δ) (cl : ColumnCover A Lc capCL δ)
    (hRS : tailMass nextX capRS ≤ bs) (hRL : tailMass nextX capRL ≤ bl)
    (hCS : tailMass nextY capCS ≤ bs) (hCL : tailMass nextY capCL ≤ bl)
    (strict : 6*δ+4*bs*bl < 2*e) : False := by
  obtain ⟨u,hu,hus,hul,ua⟩ := two_scale (fun j i => A i j) Sr Lr capRS capRL
    nextX δ nx rcaps rs rl
  obtain ⟨z,hz,hzs,hzl,za⟩ := two_scale A Sc Lc capCS capCL nextY δ ny ccaps cs cl
  have lu : Local Sr Lr bs bl u := ⟨hu, hus.trans hRS, hul.trans hRL⟩
  have lz : Local Sc Lc bs bl z := ⟨hz, hzs.trans hCS, hzl.trans hCL⟩
  have c1 : pay A nextX ey ≤ pay A nextX y + δ :=
    average_le nx (fun i => by linarith [(abs_le.mp (colApprox i)).2])
  have c2 : pay A nextX y ≤ pay A u y + 2*δ := by
    unfold pay
    rw [←dot_swap nextX y A, ←dot_swap u y A]
    apply average_le hy.1
    intro j
    linarith [(abs_le.mp (ua j)).1]
  have c3 : pay A x nextY ≤ pay A ex nextY + δ := by
    unfold pay
    rw [←dot_swap x nextY A, ←dot_swap ex nextY A]
    apply average_le ny
    intro j
    linarith [(abs_le.mp (rowApprox j)).1]
  have c4 : pay A x z ≤ pay A x nextY + 2*δ :=
    average_le hx.1 (fun i => by linarith [(abs_le.mp (za i)).2])
  have l1 := (abs_le.mp (local_error lu hy hA hM agree)).2
  have l2 := (abs_le.mp (local_error hx lz hA hM agree)).1
  linarith only [c1,c2,c3,c4,rowCut,colCut,rowUpper u lu,colLower z lz,l1,l2,strict]

end Paper01.FrontSurvivor
