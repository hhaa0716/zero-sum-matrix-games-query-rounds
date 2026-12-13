import S4Base
import S3End
import Z3Terminal

/-! Realize a family of prior-specific three-batch scripts in the original
query model. The hidden pathwise credit is used only to bound failure. -/
namespace Thin
open Paper01 Paper01.Adaptive Paper01.PathCollision Paper01.FirstReadNormalForm
open Paper01.ValueQueryModel Paper01.Upper.IntervalSolver Paper01.Upper.OutputMatch
open BinaryReduction.WholeWindow MeasureTheory Bandit Batch2 Complexity
open scoped Classical
noncomputable section
variable {n M R J : ℕ} [NeZero n] {s : ℝ} {P : Param n M s}

theorem FullTree.script (F : FullTree P R) (hJ : 0 < J)
    {p : Grid n J → ℝ} (hp : Prob p) :
    ∃ c : Script n J (3*R), E p (c.bad (4*charge P) (s/2)) ≤ 1/8 := by
  obtain ⟨q,step,y,obs,r,count,e⟩ := F J hJ p hp
  let extract := fun v : ShowGame n => Thin.decode P v.f v.v
  let c : Script n J (3*R) := ⟨q,fun a => extract (see P (y a)),step,
    fun a b h => congrArg extract (obs a b h)⟩
  refine ⟨c,(E_mono hp ?_).trans e⟩
  intro a
  obtain ⟨nn,good⟩ := (r a).terminal hJ
  unfold Script.bad
  split
  · exact le_min zero_le_one nn
  · rename_i miss
    refine le_min le_rfl (le_of_not_gt ?_)
    intro small
    exact miss ⟨count a small,(good small).2⟩

set_option maxHeartbeats 500000 in
theorem FullTree.common (F : FullTree P R) (hJ : 0 < J) :
    ∃ q : Profile n J (3*R) (4*charge P) (s/2) → ℝ, Prob q ∧
      ∀ a, E q (fun g => (realize g).bad (4*charge P) (s/2) a) ≤ 1/8 := by
  let D := Profile n J (3*R) (4*charge P) (s/2)
  let encode := fun c : Script n J (3*R) =>
    (⟨fun a => decide (c.hit (4*charge P) (s/2) a),c,fun _ => rfl⟩ : D)
  have ex : Nonempty D := by
    let p : Grid n J → ℝ := Pi.single (Classical.arbitrary (Grid n J)) (1:ℝ)
    exact ⟨encode (F.script hJ (p:=p) (single_mem_stdSimplex ℝ _)).choose⟩
  apply remove_prior (fun a (g : D) => (realize g).bad (4*charge P) (s/2) a)
  intro p hp
  obtain ⟨c,e⟩ := F.script hJ hp
  let g := encode c
  refine ⟨_,single_mem_stdSimplex ℝ g,?_⟩
  have eq (a : Grid n J) :
      (realize g).hit (4*charge P) (s/2) a ↔ c.hit (4*charge P) (s/2) a := by
    have h := g.property.choose_spec a
    change decide (c.hit (4*charge P) (s/2) a) =
      decide ((realize g).hit (4*charge P) (s/2) a) at h
    exact decide_eq_decide.mp h.symm
  have atom (a : Grid n J) :
      E (Pi.single g (1:ℝ)) (fun u => (realize u).bad (4*charge P) (s/2) a) =
      c.bad (4*charge P) (s/2) a := by
    unfold E
    rw [Finset.sum_eq_single g]
    · simp only [Pi.single_eq_same,one_mul,Script.bad,eq a]
    · intro u _ ne;rw [Pi.single_eq_of_ne ne,zero_mul]
    · simp
  exact (E_mono hp fun a => (atom a).le).trans e

set_option maxHeartbeats 650000 in
theorem FullTree.solve (F : FullTree P R) (kind : InputClass) :
    Complexity.Exact n kind s (3*R) (4*charge P) := by
  have hs : 0 < s := pos_of_mul_pos_left (by linarith [P.goal,P.hh] : 0<s*M) P.mp.le
  obtain ⟨J,h⟩ := exists_nat_gt (4/s)
  have pos : 0 < (J:ℝ) := lt_trans (by positivity) h
  have hJ : 0 < J := Nat.cast_pos.mp pos
  have hsize : 2*(1/J:ℝ) ≤ s/2 := by
    rw [← mul_div_assoc,div_le_iff₀ pos]
    linarith [(div_lt_iff₀ hs).mp h]
  have hQ : 0 < 4*charge P := mul_pos (by norm_num) P.cp
  obtain ⟨q,hq,risk⟩ := F.common hJ
  let Ω := Profile n J (3*R) (4*charge P) (s/2)
  let meas : MeasurableSpace Ω := ⊤
  let sg : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let ask := fun g : Ω => (realize g).query (4*charge P)
  let out := fun (g : Ω) tr => pack .both ((realize g).read (4*charge P) tr)
  refine ⟨Ω,inferInstance,meas,(coins hq).toMeasure,inferInstance,sg,ask,out,?_⟩
  intro A hA
  let L : Raw n := fun i => A i.1 i.2
  refine ⟨fun g => ⟨((realize g).hard hQ L).1,((realize g).hard hQ L).2.1⟩,?_⟩
  have e := lt_of_le_of_lt (risk (grid J L)) (by norm_num : (1:ℝ)/8 < 1/4)
  apply Complexity.chance3 hq _ _ e
  · intro g bad
    unfold Script.bad
    split
    · rename_i good
      have pair := (realize g).win hQ hJ hsize L (fun i => allowed_bounded hA _ _) good
      rw [show 2*(s/2)=s by ring] at pair
      exact False.elim (bad (packGood .both A _ pair))
    · rfl
  · intro g;unfold Script.bad;split <;> norm_num

#print axioms FullTree.script
#print axioms FullTree.common
#print axioms FullTree.solve
end
end Thin
