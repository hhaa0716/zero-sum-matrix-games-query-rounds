import GapEndProtocol

/-! Run both endpoint kernels in the same purchases from the original
table: first read transposed candidate rows as columns and complemented
candidate rows as rows, then reverse the roles for the selected columns.
The reader obtains both states, even if only one promise is satisfied. -/
namespace Paper01.GapEndDual
open BinaryReduction.FrontTwoBatch GapEndProtocol
noncomputable section
variable {n B m : ℕ} {S M V N : Type}

def low (A : Board n) : Board n := fun p => A (p.2,p.1)
def high (A : Board n) : Board n := fun p => 1-A p
variable (L : Kernel n B m S M) (R : Kernel n B m V N)

def policy : Policy n 1 B 0 m (S × V) (M × N) where
  initial := (L.initial,R.initial)
  probes r v _ := ⟨R.rows r v.2,L.rows r v.1,Fin.elim0,Fin.elim0⟩
  middle r v A := (choose L (low A) r v.1,choose R (high A) r v.2)
  empirical r v _ := ⟨L.cols r v.1,R.cols r v.2⟩
  advance r v A := (L.finish r v.1 (fun i k => A (L.cols r v.1 k,i)),
    R.finish r v.2 (fun i k => 1-A (i,R.cols r v.2 k)))

theorem first (A : Board n) (r : ℕ) (s : S × V) :
    firstView (policy L R) A r s =
    (choose L (low A) r s.1,choose R (high A) r s.2) := by
  apply Prod.ext
  · change L.select r s.1 _ = L.select r s.1 _
    congr 1
    funext i j
    exact masked_mem (first_col ((policy L R).probes r s) 0 j i)
  · change R.select r s.2 _ = R.select r s.2 _
    congr 1
    funext i j
    exact congrArg (fun x : ℚ => 1-x) (masked_mem (first_row ((policy L R).probes r s) 0 i j))

theorem advance (A : Board n) (r : ℕ) (s : S × V) :
    advanceState (policy L R) A r s =
    (next L (low A) r s.1,next R (high A) r s.2) := by
  unfold advanceState
  rw [first]
  let v := (choose L (low A) r s.1,choose R (high A) r s.2)
  apply Prod.ext
  · change L.finish r v.1 _ = L.finish r v.1 _
    congr 1
    funext i k
    exact masked_mem (second_row ((policy L R).empirical r v) 0 k i)
  · change R.finish r v.2 _ = R.finish r v.2 _
    congr 1
    funext i k
    exact congrArg (fun x : ℚ => 1-x) (masked_mem (second_col ((policy L R).empirical r v) 0 i k))

theorem states (A : Board n) (H : ℕ) :
    state (policy L R) A H = (iterate L (low A) H,iterate R (high A) H) := by
  induction H with
  | zero => rfl
  | succ r ih => simp only [state,iterate,advance,ih]

theorem actual (A : Board n) (H : ℕ) :
    let P := policy L R
    let tr := Adaptive.run (ask P) (fun _ => A) (2*H)
    tr.length = 2*H ∧ Adaptive.queryCount tr ≤ min (n^2) (H*(2*n*B+2*n*m)) ∧
      decode P H tr = (iterate L (low A) H,iterate R (high A) H) := by
  simpa only [budget,Nat.mul_zero,Nat.add_zero,Nat.mul_one,states] using actual_run (policy L R) H A

#print axioms actual
end
end Paper01.GapEndDual
