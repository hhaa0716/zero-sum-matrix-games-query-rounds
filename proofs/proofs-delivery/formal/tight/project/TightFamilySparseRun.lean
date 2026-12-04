import TightSparsePolicy
import TightFamilyCertificate

/-! The sparse-certificate procedure on the actual hidden-prefix boards.
Neither the candidate column multiset nor the protocol is allowed the
hidden row addresses, the secret words, or the bit. -/
namespace Paper01.TightFamilySparseRun
open FrontEncoding FrontGame TightSparsePolicy
noncomputable section
open scoped Classical
variable {h l m : ℕ}

theorem certificate (hh : 0<h) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    existsCertificate h (1/2) (board b xr dig) ↔ b = false := by
  simpa only [existsCertificate, valid, mul_one_div] using
    TightFamilyCertificate.certificate_iff hh b xr dig

theorem verdict (hh : 0<h) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    run h (1/2) (board b xr dig) (2*FrontPay.count h l+1)
      (.search ∅ (fun _ _ => 0)) = .done (!b) := by
  have ok := search_correct h (1/2) (board b xr dig) (FrontPay.count h l) ∅
    (fun _ _ => 0) (by simp) (by simp)
    (by simpa [exceptions] using TightFamilyCertificate.exceptional_card b xr dig)
  rw [propext (certificate hh b xr dig)] at ok
  cases b <;> simpa using ok

abbrev detector (h l m : ℕ) :=
  machine (I:=Fin (dimension h l m)) (J:=Fin (dimension h l m)) h (1/2)

abbrev start (h l m : ℕ) :=
  initial (I:=Fin (dimension h l m)) (J:=Fin (dimension h l m))

theorem machine_verdict (hh : 0<h) (b : Bool)
    (xr : FrontPay.RowLabel h l → Fin (m^(l+1))) (dig : Fin h → Word l m) :
    TightBatchMachine.iterate (detector h l m) (start h l m)
      (fun p => board b xr dig p.1 p.2) (2*FrontPay.count h l+1) = .done (!b) := by
  have ok := TightSparsePolicy.verified h (1/2) (board b xr dig) (FrontPay.count h l)
    (by simpa [exceptions] using TightFamilyCertificate.exceptional_card b xr dig)
  rw [propext (certificate hh b xr dig)] at ok
  cases b <;> simpa [detector,start] using ok

theorem machine_width (s : State (Fin (dimension h l m)) (Fin (dimension h l m))) :
    ((detector h l m).batch s).length ≤ dimension h l m*(h+1) := by
  simpa [detector, machine, Nat.mul_add] using
    (width h (1/2) s)

#print axioms verdict
#print axioms machine_verdict
end
end Paper01.TightFamilySparseRun
