import M5Designated
import Q5Decode
import Q5Bounds
import M5Compile

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

open Paper01.Upper.IntervalSolver BinaryReduction.WholeWindow
def answer (ht : 0<T) (hk : 0<K) (x : Page n K) : Answer n :=
  let avg := (∑ j ∈ range T, x.Z j)/T
  let p : Mix (Fin K) := ⟨uniform K,uniform_prob hk⟩
  ⟨avg-6/T,avg+6/T,Review.blend ht (fun t => Batch2.push (fun j => (x.F t j).1) p),
    Review.blend ht (fun t => Batch2.push (fun j => (x.F t j).2) p)⟩

def Good (T : ℕ) (a : Grid n J) (x : Page n K) :=
    (∀ j<T,center (board a) (x.F j) = x.Z j) ∧
    ∀ i ∈ (univ : Team n),tally (board a) x.F i 0 T ≤ 6

theorem decode (ht : 0<T) (hk : 0<K) (a : Grid n J) (x : Page n K) (h : Good T a x) :
    Batch2.valid (12/T) (board a) (answer ht hk x) := by
  have val (i : Label n) : (∑ j ∈ range T,dev (board a) (x.F j) i) ≤ 6 := by
    simpa only [tally,Nat.Ico_zero_eq_range] using h.2 i (mem_univ _)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    have e := val (false,j)
    simp only [col_dev hk] at e
    have z : ∑ t ∈ range T, center (board a) (x.F t) = ∑ t ∈ range T,x.Z t :=
      sum_congr rfl fun t h' => h.1 t (mem_range.mp h')
    rw [sum_sub_distrib,z] at e
    simp only [answer,blend_mean,push_mean,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro j
    have e := val (true,j)
    simp only [row_dev] at e
    have z : ∑ t ∈ range T, center (board a) (x.F t) = ∑ t ∈ range T,x.Z t :=
      sum_congr rfl fun t h' => h.1 t (mem_range.mp h')
    rw [sum_sub_distrib,z] at e
    simp only [answer,blend_mean,push_mean,←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp only [answer,width]
    exact le_of_eq (by ring)

theorem compile [NeZero n] (T K r : ℕ) (hT : 0<T) (hK : 0<K) (hs : 0<s)
    (lo : 64/s ≤ (T:ℝ)) (q' : ℝ) (bound : q ≤ q') (hq : 0<q')
    (e' : ℝ) (small : e ≤ e') (op : ∀ J : ℕ, 0<J → Can r q e (@Good n J K T))
    (D : InputClass) :
    Solves n D r q' e' (Batch2.success s) := by
  obtain ⟨J,hj,u⟩ := grid_size (by positivity : 0<s/4)
  have g : Can r q' e' (fun (a : Grid n J) y => Batch2.valid (12/T) (board a) y) :=
    ((op J hj).map (answer hT hK) (decode hT hK)).mono bound small (fun _ _ => id)
  apply g.solve hq D
  intro A ha y w
  have err : 12/(T:ℝ) ≤ s/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(div_le_iff₀ hs).mp lo])
  exact Batch2.transfer w.1 (approx hj ha) (by linarith only [w.2,err,u])

#print axioms decode
#print axioms compile
end
end Review.Scan
