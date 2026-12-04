import TightFlat
import TightPoolPair
import TightTape
import TightMWIdeal

/-! The actual pool protocol retains an input-independent product tape;
the finite-horizon comparison applies to each fixed input board. -/
namespace Paper01.TightProbability
open TightMW TightPool TightBlock FrontPrivatePath MeasureTheory
open scoped Classical
noncomputable section
variable {n k d : ℕ} [NeZero n]

abbrev pairLaw (d : ℕ) := (law d).prod (law d)
abbrev outerLaw (T d : ℕ) := Measure.pi (fun _ : Fin T => pairLaw d)
abbrev Tape (T d : ℕ) := Fin T → Seeds d × Seeds d

instance seedInhabited (d : ℕ) : Inhabited (Seeds d × Seeds d) :=
  ⟨(fun _ => ((0:unitInterval),0),fun _ => ((0:unitInterval),0))⟩

omit [NeZero n] in
theorem rate_lower (p : Dist n) (η : ℝ) (he : 0≤η) (k : ℕ)
    (f : Fin n → ℕ) :
    1/(1+η)^k ≤ successRate p (fun i => acc η he k (f i)) := by
  calc
    _ = ∑ i, p.val i * (1/(1+η)^k) := by
      rw [← Finset.sum_mul,p.property.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (TightWeights.mult_bounds he k (f i)).1 (p.property.1 i)

omit [NeZero n] in
theorem tail (p : Dist n) (η : ℝ) (he : 0≤η) (k d : ℕ) (f : Fin n → ℕ) :
    (1-successRate p (fun i => acc η he k (f i)))^d ≤
    (1-1/(1+η)^k)^d := by
  apply pow_le_pow_left₀ (by linarith [(successRate_mem p (fun i => acc η he k (f i))).2])
  linarith [rate_lower p η he k f]

theorem sample_bound (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (hk : 0<k)
    (t : ℕ) (h : Hist n) (v : Fin n × Fin n) :
    let δ := (1-1/(1+η)^k)^d
    MeasurableSet {z | TightFlat.sample A η he k d t h z = v} ∧
    (1-2*δ)*(rowP A η h v.1*colP A η h v.2) ≤
      (pairLaw d).real {z | TightFlat.sample A η he k d t h z = v} := by
  let R := (1+η)^k
  have hs : 1 ≤ R := one_le_pow₀ (by linarith)
  have hR : 0<R := by linarith
  have hz : 0 ≤ 1-1/R := sub_nonneg.mpr ((div_le_one hR).mpr hs)
  let δ := (1-1/R)^d
  have hδ : δ≤1 := pow_le_one₀ hz (by linarith [one_div_pos.mpr hR])
  let cut := h.take (t%k)
  let base := h.drop (t%k)
  let p := TightWeights.rowDist A he base
  let q := TightWeights.colDist A he base
  let a := rowAcc A η he k cut
  let b := colAcc A η he k cut
  have hcut : cut.length≤k := (List.length_take_le ..).trans (Nat.mod_lt _ hk).le
  have app : cut++base=h := List.take_append_drop .. 
  have rtilt : p.val v.1 * (a v.1).val/successRate p a = rowP A η h v.1 :=
    (TightWeights.row_tilt A he k cut base hcut v.1).trans (congrArg (fun g=>rowP A η g v.1) app)
  have ctilt : q.val v.2 * (b v.2).val/successRate q b = colP A η h v.2 :=
    (TightWeights.col_tilt A he k cut base hcut v.2).trans (congrArg (fun g=>colP A η g v.2) app)
  have hb := pair_atom (d:=d) p q a b v.1 v.2 δ hδ
    ((one_div_pos.mpr hR).trans_le (rate_lower p η he k (rowScore A cut)))
    ((one_div_pos.mpr hR).trans_le (rate_lower q η he k (colScore A cut)))
    (tail p η he k d (rowScore A cut)) (tail q η he k d (colScore A cut))
  dsimp only at hb
  rw [rtilt,ctilt] at hb
  exact ⟨hb.1, (mul_le_mul_of_nonneg_right (show 1-2*δ≤(1-δ)^2 by nlinarith [sq_nonneg δ])
    (mul_nonneg (rowP_pos A he h _).le (colP_pos A he h _).le)).trans hb.2⟩

def certified (A : TightMW.Board n) (s η : ℝ) (he : 0≤η) (k d B : ℕ) (u : Tape (B*k) d) :=
  TightMWIdeal.Good A s (TightOuter.outer A η he k d (tapeAt u) B)

theorem actual_success (A : TightMW.Board n) {s η : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hη : η=s/8) (he : 0≤η) (hk : 0<k) (B : ℕ) (hT : 0<B*k)
    (ht : 128*Real.log (6*(2*(n:ℝ))^2)/s^2 ≤ ((B*k:ℕ):ℝ))
    (hp : 2*((B*k:ℕ):ℝ)*(1-1/(1+η)^k)^d ≤ 1/12) :
    MeasurableSet {z | certified A s η he k d B z} ∧
      2/3 ≤ (outerLaw (B*k) d).real {z | certified A s η he k d B z} := by
  have base : 1 ≤ (1+η)^k := one_le_pow₀ (by linarith)
  have nonneg : 0 ≤ 1-1/(1+η)^k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr base)
  let δ := (1-1/(1+η)^k)^d
  have comparison := TightTape.event_bound (pairLaw d) A he
    (show 0 ≤ 2*δ by dsimp only [δ]; positivity) (B*k) (TightFlat.sample A η he k d)
    (TightMWIdeal.Good A s)
    (fun t h v => (sample_bound A η he hk t h v).1)
    (fun t _ h _ v => (sample_bound A η he hk t h v).2)
  have same (z : Tape (B*k) d) :
      Paper01.Upper.VaryingSeed.run (TightFlat.sample A η he k d) TightFlat.appendMove (B*k) 0 [] z =
        TightOuter.outer A η he k d (tapeAt z) B := by
    rw [run_eq_forward, TightFlat.outer_eq A η he hk]
    rfl
  have eqset : {z : Tape (B*k) d | TightMWIdeal.Good A s
        (Paper01.Upper.VaryingSeed.run (TightFlat.sample A η he k d) (fun _ h v => v::h) (B*k) 0 [] z)} =
      {z | certified A s η he k d B z} := by
    ext z
    change TightMWIdeal.Good A s (Paper01.Upper.VaryingSeed.run (TightFlat.sample A η he k d)
      TightFlat.appendMove (B*k) 0 [] z) ↔ _
    rw [same]
    rfl
  rw [eqset] at comparison
  refine ⟨comparison.1, ?_⟩
  have hi := TightMWIdeal.success A hs hs1 hη (B*k) hT ht
  have cmp := comparison.2
  change _ ≤ (outerLaw (B*k) d).real {z | certified A s η he k d B z} at cmp
  change 2*((B*k:ℕ):ℝ)*δ ≤ _ at hp
  linarith only [hi,cmp,hp]

#print axioms actual_success

end
end Paper01.TightProbability
