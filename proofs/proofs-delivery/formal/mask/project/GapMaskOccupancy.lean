import UniformBlocks
import Mathlib.Tactic.Positivity

/-! A balanced public row partition at every dimension, and the exact first
uniform sampling block used to hit any designated member of the partition. -/
namespace Paper01.GapMaskOccupancy
open Finset MeasureTheory Upper
noncomputable section

def tag {n m : ℕ} (hm : 0 < m) (i : Fin n) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ hm⟩

theorem group_count {n d : ℕ} (hd : 16 ≤ d) (hn : d ≤ n) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧ 16*m ≤ d ∧ d ≤ 32*m := by
  exact ⟨d/16,by omega,by omega,by omega,by omega⟩

def bucket {n m : ℕ} (hm : 0 < m) (b : Fin m) : Finset (Fin n) :=
  univ.filter (fun i => tag hm i = b)

theorem bucket_size {n m : ℕ} (hm : 0 < m) (b : Fin m) :
    n / m ≤ (bucket (n := n) hm b).card := by
  let S := bucket (n := n) hm b
  have hval (a : Fin (n/m)) : a.val*m+b.val < n := by
    calc
      a.val*m+b.val < a.val*m+m := Nat.add_lt_add_left b.isLt _
      _ = (a.val+1)*m := by ring
      _ ≤ (n/m)*m := Nat.mul_le_mul_right m a.isLt
      _ ≤ n := Nat.div_mul_le_self n m
  let f (a : Fin (n/m)) : S := ⟨⟨a.val*m+b.val,hval a⟩,by
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fin.ext ?_⟩
    change (a.val*m+b.val) % m = b.val
    simp [Nat.add_mod,Nat.mod_eq_of_lt b.isLt]⟩
  have inj : Function.Injective f := by
    intro a z h
    have q := congrArg (fun v : S => v.val.val) h
    change a.val*m+b.val = z.val*m+b.val at q
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel q))
  simpa [S] using Fintype.card_le_of_injective f inj

def uniform (n : ℕ) [NeZero n] : stdSimplex ℝ (Fin n) :=
  ⟨fun _ => 1/(n:ℝ),fun _ => by positivity,by simp [NeZero.ne n]⟩

def pool (n d : ℕ) [NeZero n] (u : unitInterval) : Fin d → Fin n :=
  UniformBlocks.drawBlock d (uniform n) u

theorem hit_law {n m d : ℕ} [NeZero n] (hm : 0 < m) (hn : 2*m ≤ n)
    (hd : 16*m ≤ d) (b : Fin m) :
    MeasurableSet {u : unitInterval | ∃ k, tag hm (pool n d u k) = b} ∧
      (8:ℝ)/9 ≤ (volume : Measure unitInterval).real
        {u | ∃ k, tag hm (pool n d u k) = b} := by
  classical
  let S := bucket (n:=n) hm b
  let M := SamplingHit.miss d S
  let f := UniformBlocks.drawBlock d (uniform n)
  have fmeas := (UniformBlocks.drawBlock_spec d (uniform n)).1
  have mb : MeasurableSet (f ⁻¹' (M : Set _)) := fmeas M.measurableSet
  have eh : {u : unitInterval | ∃ k, tag hm (pool n d u k) = b} =
      (f ⁻¹' (M : Set _))ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_preimage,mem_coe]
    rw [show f u ∈ M ↔ ∀ k, f u k ∉ S from SamplingHit.mem_miss]
    simp [S,bucket,f,pool]
  rw [eh,measureReal_compl mb,probReal_univ]
  refine ⟨mb.compl,?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc : n ≤ 2 * (S.card*m) := by
    have pd := Nat.mod_add_div n m
    have md := Nat.mod_lt n hm
    have qpos : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).2 (by omega)
    have qlarge : m ≤ n/m*m := by simpa using Nat.mul_le_mul_right m qpos
    have hb := Nat.mul_le_mul_right m (bucket_size (n:=n) hm b)
    rw [Nat.mul_comm m (n/m)] at pd
    change n/m*m ≤ S.card*m at hb
    omega
  have heavy : 1/(2*(m:ℝ)) ≤ ∑ i ∈ S, (uniform n).val i := by
    simp only [uniform,Finset.sum_const,nsmul_eq_mul]
    have hc' : (n:ℝ) ≤ 2*((S.card:ℝ)*m) := by exact_mod_cast hc
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) hn').2
    nlinarith only [hc']
  have sample : Real.log (({b}:Finset (Fin m)).card:ℝ) - Real.log (1/9) ≤
      (d:ℝ) * (1/(2*m)) := by
    have log9 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (9:ℝ))
    have hd' : (16:ℝ)*m ≤ d := by exact_mod_cast hd
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    simp only [card_singleton,Nat.cast_one,Real.log_one,zero_sub,one_div,Real.log_inv,neg_neg]
    nlinarith [mul_le_mul_of_nonneg_right log9 (show 0 ≤ 2*(m:ℝ) by positivity)]
  have bound := SamplingHit.any_miss_le_failure ({b}:Finset (Fin m)) (bucket (n:=n) hm)
    d (uniform n).val (uniform n).property.2 (uniform n).property.1 _ (1/9)
    (by norm_num) (by simp) (fun i hi => by simpa [mem_singleton.mp hi] using heavy) sample
  have bad : (volume : Measure unitInterval).real (f ⁻¹' (M : Set _)) ≤ 1/9 := by
    rw [UniformBlocks.block_event]
    simpa [M,S] using bound
  linarith

theorem hit_tape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (seed : Ω → unitInterval) (ms : Measurable seed) (law : μ.map seed = volume)
    {n m d : ℕ} [NeZero n] (hm : 0 < m) (hn : 2*m ≤ n) (hd : 16*m ≤ d) (b : Fin m) :
    MeasurableSet {ω | ∃ k, tag hm (pool n d (seed ω) k) = b} ∧
      (8:ℝ)/9 ≤ μ.real {ω | ∃ k, tag hm (pool n d (seed ω) k) = b} := by
  obtain ⟨meas,mass⟩ := hit_law hm hn hd b
  refine ⟨ms meas,?_⟩
  rw [← law,Measure.real,Measure.map_apply ms meas] at mass
  exact mass

/-- Only the marginal law of the first row block enters the bound. All
other row and column data on the private tape may depend on this block. -/
theorem hit_of_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m d : ℕ} [NeZero n] (read : Ω → Fin d → Fin n) (mr : Measurable read)
    (law : μ.map read = (volume : Measure unitInterval).map (pool n d))
    (hm : 0 < m) (hn : 2*m ≤ n) (hd : 16*m ≤ d) (b : Fin m) :
    MeasurableSet {ω | ∃ k, tag hm (read ω k) = b} ∧
      (8:ℝ)/9 ≤ μ.real {ω | ∃ k, tag hm (read ω k) = b} := by
  let E := {w : Fin d → Fin n | ∃ k, tag hm (w k) = b}
  have me : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  have mp : Measurable (pool n d) := (UniformBlocks.drawBlock_spec d (uniform n)).1
  change MeasurableSet (read ⁻¹' E) ∧ _ ≤ μ.real (read ⁻¹' E)
  refine ⟨mr me,?_⟩
  rw [Measure.real,← Measure.map_apply mr me,law,Measure.map_apply mp me]
  exact (hit_law hm hn hd b).2

#print axioms hit_tape
#print axioms hit_of_law
end
end Paper01.GapMaskOccupancy
