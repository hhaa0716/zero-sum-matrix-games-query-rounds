import Q5Regret
import M5Filtration

namespace Review
open Batch2 Real Finset Paper01.Upper.IntervalSolver
open scoped Classical
noncomputable section
namespace PaperOnline
variable {I : Type} [Fintype I] [Nonempty I] {T : ℕ} [NeZero T]

open Batch2.Filtration
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {F : ℕ → MeasurableSpace Ω}
    {t : ℕ} {v : Ω → I → ℝ} {Q Q' : Ω → (I → ℝ) → ℝ}

/-- A conditional distribution supported on the finitely many realized payoff vectors.
The equation defining the version is over all measurable events of the past. -/
def Conditional (μ : Ω → ℝ) (F : ℕ → MeasurableSpace Ω) (t : ℕ)
    (v : Ω → I → ℝ) (Q : Ω → (I → ℝ) → ℝ) : Prop :=
  (∀ x, ∀ z,0≤Q x z) ∧ (∀ x, ∑ z ∈ univ.image v,Q x z = 1) ∧
  (∀ x z,z ∉ univ.image v → Q x z=0) ∧
  (∀ z r, @MeasurableSet Ω (F t) {x | Q x z=r}) ∧
  ∀ z S, @MeasurableSet Ω (F t) S →
    (∑ x, μ x*(if x∈S then Q x z else 0)) = ∑ x,μ x*(if x∈S ∧ v x=z then 1 else 0)

def pushLaw (v : Ω → I → ℝ) (p : Ω → ℝ) (z : I → ℝ) :=
  E p (fun y => if v y=z then 1 else 0)

omit [Nonempty I] in
theorem integrate (v : Ω → I → ℝ) (p : Ω → ℝ) (g : (I → ℝ) → ℝ) :
    (∑ z∈univ.image v,pushLaw v p z*g z) = E p (fun x => g (v x)) := by
  unfold pushLaw E
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have mem : v x ∈ univ.image v := mem_image_of_mem _ (mem_univ _)
  simp [mul_ite,ite_mul,mem]

omit [Fintype Ω] in
theorem measurable_atom [Finite Ω] (F : ℕ → MeasurableSpace Ω) (t : ℕ) (x : Ω) :
    @MeasurableSet Ω (F t) {y | Batch2.Filtration.atom F t y = Batch2.Filtration.atom F t x} := by
  let m := F t
  let g := fun S : Set Ω => {y | (S ∈ Batch2.Filtration.atom F t y ↔ S ∈ Batch2.Filtration.atom F t x)}
  have eq : {y | Batch2.Filtration.atom F t y = Batch2.Filtration.atom F t x} = ⋂ S, g S := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,g]
    exact ⟨fun h S => by rw [h],fun h => Set.ext h⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro S
  by_cases hs : @MeasurableSet Ω (F t) S
  · by_cases hx : x∈S
    · have e : g S=S := by ext y;simp [g,Batch2.Filtration.atom,hs,hx]
      rw [e];exact hs
    have e : g S = Sᶜ := by ext y;simp [g,Batch2.Filtration.atom,hs,hx]
    rw [e];exact hs.compl
  have e : g S = Set.univ := by ext y;simp [g,Batch2.Filtration.atom,hs]
  rw [e]
  exact MeasurableSet.univ

omit [Fintype Ω] in
theorem known_measurable [Finite Ω] {Y : Type} {g : Ω → Y} (h : Known (Batch2.Filtration.atom F t) g) (z : Y) :
    @MeasurableSet Ω (F t) {x | g x=z} := by
  let U := {x // g x=z}
  have e : {x | g x=z} = ⋃ x : U, {y | Batch2.Filtration.atom F t y=Batch2.Filtration.atom F t x.val} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ => (h x y.val hy).trans y.property⟩
  rw [e]
  exact MeasurableSet.iUnion (fun x => measurable_atom F t x.val)

omit [Nonempty I] [NeZero T] in
theorem canonical {P : ℕ → Ω → Ω → ℝ} (h : Kernel μ (Batch2.Filtration.atom F) P T) (ht : t<T) :
    Conditional μ F t v (fun x => pushLaw v (P t x)) := by
  refine ⟨fun x z => E_nn (h.valid _ ht x)
    (fun _ => ite_nonneg zero_le_one le_rfl),?_,?_,?_,?_⟩
  · intro x
    simpa using (integrate v (P t x) (fun _ => 1)).trans (E_const (h.valid _ ht x) 1)
  · intro x z hz
    have e (y) : v y≠z := fun eq => hz (mem_image.mpr ⟨y,mem_univ _,eq⟩)
    simp [pushLaw,E,e]
  · intro z a
    exact known_measurable (g:=fun x => pushLaw v (P t x) z)
      (fun x y e => by simp only [h.known t ht x y e]) a
  intro z S hS
  let g := fun x => if x∈S then (1:ℝ) else 0
  have known : Known (Batch2.Filtration.atom F t) g := by
    intro x y e
    have a : x∈S ↔ y∈S := by
      have u : S ∈ Batch2.Filtration.atom F t x ↔ S ∈ Batch2.Filtration.atom F t y := by rw [e]
      simpa only [Batch2.Filtration.atom,Set.mem_ofPred_eq,hS,true_and] using u
    simp only [g,a]
  have eq := h.apply t ht (fun x => if v x=z then 1 else 0) g known
  convert eq.symm using 1
  · unfold E pushLaw
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S <;> simp [g,hx,E]
  unfold E
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [g,hx]

#print axioms canonical
omit [Nonempty I] in
theorem mass_event (p : Prob μ) (x : Ω) (hx : μ x ≠ 0) :
    0 < ∑ y, if Batch2.Filtration.atom F t y = Batch2.Filtration.atom F t x then μ y else 0 := by
  have s := single_le_sum (f:=fun y => if Batch2.Filtration.atom F t y=Batch2.Filtration.atom F t x then μ y else 0)
    (fun y _ => ite_nonneg (p.1 y) le_rfl) (mem_univ x)
  rw [if_pos rfl] at s
  exact (lt_of_le_of_ne (p.1 x) (Ne.symm hx)).trans_le s

omit [Nonempty I] in
theorem Conditional.unique (p : Prob μ) (h : Conditional μ F t v Q)
    (h' : Conditional μ F t v Q') (x : Ω) (hx : μ x ≠ 0) : Q x=Q' x := by
  funext z
  let S := {y | Batch2.Filtration.atom F t y=Batch2.Filtration.atom F t x}
  have a := measurable_atom F t x
  have m := mass_event (F:=F) (t:=t) p x hx
  have eq (q) (hq : Conditional μ F t v q) :
      (∑ y,if Batch2.Filtration.atom F t y=Batch2.Filtration.atom F t x then μ y else 0)*q x z =
        ∑ y,μ y*(if y∈S ∧ v y=z then 1 else 0) := by
    have qeq : (∑ y,μ y*(if y∈S then q y z else 0)) =
        ∑ y,μ y*(if y∈S ∧ v y=z then 1 else 0) := by
      convert hq.2.2.2.2 z S a using 1
      all_goals
        apply sum_congr rfl
        intro y _
        by_cases sy : y ∈ S <;> simp [sy]
    rw [←qeq,sum_mul]
    apply sum_congr rfl
    intro y _
    by_cases e : Batch2.Filtration.atom F t y=Batch2.Filtration.atom F t x
    · have g : q y z=q x z := level (f:=fun u => q u z) (hq.2.2.2.1 z) y x e
      simp [S,e,g]
    simp [S,e]
  exact mul_left_cancel₀ m.ne' ((eq Q h).trans (eq Q' h').symm)

def conditionalRisk (Q : ℕ → Ω → (I → ℝ) → ℝ) (v : ℕ → Ω → I → ℝ)
    (T : ℕ) (X : Ω → I → ℝ) (w : Ω → ℝ) (x : Ω) :=
  ∑ t∈range T, ∑ z∈univ.image (v t), Q t x z * max (w x-E (X x) z) 0

omit [NeZero T] in
theorem lemma9_conditional (p : Prob μ) (hf : Monotone F) (ht : 0<T) (hn : T≤Fintype.card I)
    (v : ℕ → Ω → I → ℝ) (b : ∀ t<T, ∀ y i,v t y i ∈ Set.Icc (0:ℝ) 1)
    (adapt : ∀ t<T, ∀ z, @MeasurableSet Ω (F (t+1)) {x | v t x=z})
    (X : Ω → I → ℝ) (w : Ω → ℝ) (hp : ∀ x,Prob (X x)) (hw : ∀ x,w x∈Set.Icc (0:ℝ) 1)
    (fit : ∀ t<T, ∀ x,w x≤E (X x) (v t x)) :
    (∃ Q : ℕ → Ω → (I → ℝ) → ℝ, ∀ t<T, Conditional μ F t (v t) (Q t)) ∧
    (∀ Q : ℕ → Ω → (I → ℝ) → ℝ, (∀ t<T, Conditional μ F t (v t) (Q t)) →
      E μ (conditionalRisk Q v T X w) ≤ 962*scale (Fintype.card I) T) := by
  obtain ⟨P,h,e⟩ := finite_kernel p F hf T ht hn
  let Q₀ := fun t x => pushLaw (v t) (P t x)
  have law (t) (ht : t<T) : Conditional μ F t (v t) (Q₀ t) := canonical h ht
  refine ⟨⟨Q₀,law⟩,?_⟩
  intro Q hQ
  rw [scale_eq _ _ Fintype.card_pos ht]
  apply le_trans _ (e v b adapt X w hp hw fit)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  by_cases y : μ x=0
  · rw [y,zero_mul,zero_mul]
  apply congrArg (μ x * ·)
  apply sum_congr rfl
  intro t t'
  have lt := mem_range.mp t'
  rw [Conditional.unique p (hQ t lt) (law t lt) x y]
  exact integrate (v t) (P t x) (fun z => max (w x-E (X x) z) 0)

#print axioms lemma9_conditional

end PaperOnline
end
end Review

