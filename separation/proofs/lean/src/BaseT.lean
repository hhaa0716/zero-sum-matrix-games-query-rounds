import J5Finite
namespace Matched.Center
open Real Finset
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι]
def charge (v : Row n) (S : Finset (Cell n)) : ℝ := ∑ c ∈ S, (v c.1)^2
def reads (i : Fin n) (S : Finset (Cell n)) : ℝ := ((S.filter (fun c => c.1=i)).card : ℝ)
def cut (H h : ℝ) : ℝ := (max (1-h/H) 0)^4
def weighted (v : Row n) (H : ℝ) (S : Finset (Cell n)) : DT n → DT n
  | .done z => .done (z * cut H (charge v S))
  | .read c l r => .read c (weighted v H (insert c S) l) (weighted v H (insert c S) r)
def priorPay (b : ι → ℝ) (p : Law ι) (θ : ℝ) (f : Row n → Board n → ℝ) :=
  (Law.joint (fun _ : Fin n => p)).E fun z => pay θ (b ∘ z) (f (b ∘ z))
def priorLaw (n : ℕ) (b : ι → ℝ) (p : Law ι) (θ : ℝ) : Law (Board n) :=
  (Law.joint (fun _ : Fin n => p)).mix fun z =>
    (marks n θ).mix (bits θ (b ∘ z))
def observed (S : Finset (Cell n)) : DT n → Board n → Finset (Cell n)
  | .done _,_ => S
  | .read c l r, A => if A c then observed (insert c S) l A else observed (insert c S) r A
end
end Matched.Center
