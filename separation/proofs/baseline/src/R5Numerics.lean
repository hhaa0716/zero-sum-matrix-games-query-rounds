import Q5Tax
import M5Asymptotic
import R5Log
namespace Review
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine RoundBudget Filter
open scoped Classical
noncomputable section
variable {n J m K N T k l D : ℕ} {s e q g B H f u : ℝ}

def cycle (T k l D : ℕ) := ∑ t ∈ range T, (4096 + ((1+l)+(if (t+1)%D=0 then k else 0)))

structure PilotC (n T K N m k l D : ℕ) [NeZero n] (H e f q : ℝ) (p : Tuning T) : Prop where
  staged : Staged n T K
  seed : Seeding n T K m H e
  period : 0<D
  bounds : p.b ≤ f ∧ f ≤ p.L
  rare : 12*shrink p.b ≤ p.d
  long : RoundBudget.star p.L+1 < RoundBudget.star p.b+k
  short : RoundBudget.star p.L+1 < RoundBudget.star f+l
  cap : 1 ≤ p.P*((N:ℝ)-H)
  hard : 1 ≤ p.c*(n*q)
  risk : e + (2*(n:ℝ)/(n:ℝ)^4 + 2*p.d + p.P*(m+2:ℝ) +
    (p.high+3072*p.c*D^2*p.L)*T*H) +
    T*(stageRisk n K + p.c*Engine.stageCost n T K N +
      (2*n*(p.low+2*p.P*shrink p.L+p.c*p.m+1024*p.c*D^2*f)+2*(64/p.m + 2*D*shrink f))) ≤ 1/8

#print axioms PilotC.risk
end
end Review

