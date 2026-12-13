import M5Slots
import SingleLog.ScannerSeedSets

namespace Review
open Finset Paper01.SingleLog RectangleRun CumulativeScan ScannerSeedSets ScannerDeletion PaperSlots
noncomputable section
variable {n T K H M r c : ℕ}

/-- A threshold is an attained maximum over initial labels and omitted stages. -/
def Attained (I : Finset (Fin n)) (v : Fin n → Fin T → ℚ) (b : ℚ) :=
  upper I v b ∧ ∃ i ∈ I, ∃ q, v i q = b

theorem exists_attained [NeZero T] {I : Finset (Fin n)} (h : I.Nonempty)
    (v : Fin n → Fin T → ℚ) : ∃ b, Attained I v b := by
  obtain ⟨⟨i,q⟩,j,k⟩ := exists_max_image (I ×ˢ univ) (fun a => v a.1 a.2)
    (h.product univ_nonempty)
  exact ⟨v i q,fun i hi q => k (i,q) (mem_product.mpr ⟨hi, mem_univ _⟩),
    i,(mem_product.mp j).1,q,rfl⟩

theorem common_max [NeZero T] {I J : Finset (Fin n)} {v w : Fin n → Fin T → ℚ}
    (hi : I.Nonempty) (hj : J.Nonempty) (eq : ∀ b, upper I v b ↔ upper J w b) :
    ∃ b, Attained I v b ∧ Attained J w b := by
  obtain ⟨b,hb⟩ := exists_attained hi v
  obtain ⟨d,hd⟩ := exists_attained hj w
  obtain ⟨i,a,q,g⟩ := hb.2
  obtain ⟨j,u,r,e⟩ := hd.2
  have h : b=d := le_antisymm (g ▸ (eq d).mpr hd.1 i a q) (e ▸ (eq b).mp hb.1 j u r)
  exact ⟨b,hb,h.symm ▸ hd⟩

/-- Pull protection back to the actual slots, keeping one occurrence per
protected label. Repetitions of a label need no extra protection. -/
theorem actual_slots (x : Fin r → Fin n) {f : Fin c → Fin n}
    (h : support f = support x) (W : Finset (Fin c)) :
    ∃ U : Finset (Fin r), U.card ≤ W.card ∧ ∀ R : Finset (Fin r),
      U ⊆ R → ∃ V : Finset (Fin c), W ⊆ V ∧ V.image f = R.image x := by
  have ex (i) : ∃ j, x j=f i := by
    have e : f i ∈ support x := h ▸ mem_image_of_mem f (mem_univ i)
    obtain ⟨j,_,u⟩ := mem_image.mp e
    exact ⟨j,u⟩
  choose pick p using ex
  refine ⟨W.image pick,card_image_le,?_⟩
  intro R k
  refine ⟨univ.filter (fun i => f i ∈ R.image x),?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨pick i,k (mem_image_of_mem pick hi),p i⟩⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  intro hj
  have g : j ∈ support x := image_subset_image (subset_univ R) hj
  rw [←h] at g
  obtain ⟨i,hi,rfl⟩ := mem_image.mp g
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hj⟩,rfl⟩

variable [NeZero n]

def sample (x : Fin r → Fin n) (y : Fin c → Fin n)
    (R : Finset (Fin r)) (C : Finset (Fin c)) : Seeds n :=
  ⟨n,NeZero.pos n,present 0 (R.image x),present 0 (C.image y)⟩

/-- Literal deletion on unequal-length lists, with thresholds attained on
both runs. Taking the retained slots on one side to be all its slots gives
the one-sided assertion, including the m+2 versus m comparison. -/
theorem lemma24_slots (P : Setting n T K H M) (A : Table n)
    (hη : 0≤P.rate ∧ P.rate≤1/2) (horizon : T*K ≤ M)
    (x : Fin r → Fin n) (y : Fin c → Fin n) (hr : 0<r) (hc : 0<c) :
    let B := sample x y univ univ
    ∃ U : Finset (Fin r), ∃ V : Finset (Fin c),
      U.card ≤ T*(K+1) ∧ V.card ≤ T*(K+1) ∧
      ∀ R : Finset (Fin r), ∀ C : Finset (Fin c), U ⊆ R → V ⊆ C → R.Nonempty → C.Nonempty →
        let S := sample x y R C
        (∀ b<T, selectedAt (P.machine S) (P.machine B) A b) ∧
        (∀ a≤T, sameViol (P.machine S) (P.machine B) A a) ∧
        ∀ a<T, (∃ u, Attained (R.image x) (P.state S A (a+1)).rowScore u ∧
          Attained (support x) (P.state B A (a+1)).rowScore u) ∧
          (∃ u, Attained (C.image y) (P.state S A (a+1)).colScore u ∧
          Attained (support y) (P.state B A (a+1)).colScore u) := by
  let : NeZero T := ⟨by have := P.stages;omega⟩
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero c := ⟨hc.ne'⟩
  let B := sample x y univ univ
  have xn : (support x).Nonempty := univ_nonempty.image x
  have yn : (support y).Nonempty := univ_nonempty.image y
  have er : support B.rows = support x := support_present 0 _ xn
  have ec : support B.cols = support y := support_present 0 _ yn
  obtain ⟨Pr,Pc,br,bc,h⟩ := PaperSlots.lemma24 P B A T hη horizon
  obtain ⟨U,bu,ru⟩ := actual_slots x er Pr
  obtain ⟨V,bv,cv⟩ := actual_slots y ec Pc
  refine ⟨U,V,bu.trans br,bv.trans bc,?_⟩
  intro R C ur vc rn cn
  let S := sample x y R C
  obtain ⟨R',i,r'⟩ := ru R ur
  obtain ⟨C',j,c'⟩ := cv C vc
  have sr : support S.rows = R.image x := support_present 0 _ (rn.image x)
  have sc : support S.cols = C.image y := support_present 0 _ (cn.image y)
  obtain ⟨played,viol,cuts⟩ := h R' C' i j S (sr.trans r'.symm) (sc.trans c'.symm)
  refine ⟨played,viol,?_⟩
  intro a ha
  constructor
  · refine common_max (rn.image x) xn ?_
    intro b
    rw [← sr,← er]
    exact (cuts a ha b).1
  · refine common_max (cn.image y) yn ?_
    intro b
    rw [← sc,← ec]
    exact (cuts a ha b).2

#print axioms actual_slots
#print axioms common_max
#print axioms lemma24_slots
end
end Review

