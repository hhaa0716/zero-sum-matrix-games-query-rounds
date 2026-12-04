import TightOuter
import FrontPrivatePath

/-! A product tape for individual microsteps can be read in blocks: the
fixed-input action path at a block boundary is exactly the flat path. -/
namespace Paper01.TightFlat
open TightMW TightBlock TightPool FrontPrivatePath
open MeasureTheory
noncomputable section
variable {n k d : ℕ} [NeZero n]

def sample (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k d : ℕ)
    (t : ℕ) (h : Hist n) (u : Seeds d × Seeds d) : Fin n × Fin n :=
  let cut := h.take (t%k)
  let base := h.drop (t%k)
  move A η he k (TightWeights.rowDist A he base) (TightWeights.colDist A he base) u cut

def appendMove (_ : ℕ) (h : Hist n) (v : Fin n × Fin n) := v::h

def path (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (k d : ℕ) (u : ℕ → Seeds d × Seeds d)
    (t : ℕ) := forward (sample A η he k d) appendMove [] u t

theorem exec_length (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (p q : Dist n) (u : Tape k d)
    (t : ℕ) (ht : t≤k) : (exec A η he p q u t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hl : t<k := by omega
    simp only [exec,dif_pos hl,TightBlock.step,List.length_cons,ih (by omega)]

theorem segment (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (_hk : 0<k)
    (u : ℕ → Seeds d × Seeds d) (b t : ℕ) (ht : t≤k) :
    let base := path A η he k d u (b*k)
    path A η he k d u (b*k+t) =
    exec A η he (TightWeights.rowDist A he base) (TightWeights.colDist A he base)
      (TightOuter.chunk k u b) t ++ base := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let base := path A η he k d u (b*k)
    let p := TightWeights.rowDist A he base
    let q := TightWeights.colDist A he base
    let z := TightOuter.chunk k u b
    let cut := exec A η he p q z t
    have hl : t<k := by omega
    have hc : cut.length=t := exec_length A η he p q z t hl.le
    have hp : path A η he k d u (b*k+t) = cut++base := ih hl.le
    have hm : (b*k+t)%k=t := by simp [Nat.add_mod, Nat.mod_eq_of_lt hl]
    have htake : (cut++base).take t=cut := by rw [←hc,List.take_left]
    have hdrop : (cut++base).drop t=base := by rw [←hc,List.drop_left]
    change sample A η he k d (b*k+t) (path A η he k d u (b*k+t)) (u (b*k+t)) ::
      path A η he k d u (b*k+t) = exec A η he p q z (t+1) ++ base
    rw [hp]
    simp only [sample,hm,htake,hdrop,exec,dif_pos hl,TightBlock.step,List.cons_append]
    rfl

theorem outer_eq (A : TightMW.Board n) (η : ℝ) (he : 0≤η) (hk : 0<k)
    (u : ℕ → Seeds d × Seeds d) (b : ℕ) :
    TightOuter.outer A η he k d u b = path A η he k d u (b*k) := by
  induction b with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ b ih =>
    rw [Nat.succ_mul,segment A η he hk u b k le_rfl]
    simp only [TightOuter.outer,ih,block]

#print axioms outer_eq
end
end Paper01.TightFlat
