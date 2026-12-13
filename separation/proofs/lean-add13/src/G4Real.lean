import G4RealModel

/-! A second round publicly randomizes the first observation into a sign.
Nothing private is shared: the public row in the second round encodes the
sign. No assumption on the second reward beyond normalization is used. -/
namespace Review.Manuscript.Observed
open Paper01 Paper01.PathCollision Complexity Batch2 Finset MeasureTheory
open scoped Classical
noncomputable section
variable {n : ℕ}

def headRow (hn : 2 ≤ n) : Fin n := ⟨0,by omega⟩
def tailRow (hn : 2 ≤ n) : Fin n := ⟨1,by omega⟩

def publicCoin (hn : 2 ≤ n) (r : ℝ) : Actions n :=
  let i := headRow hn
  let j := tailRow hn
  let col : {p : Fin n → ℝ // Prob p} :=
    ⟨fun a => if a=i then 1 else 0,fun a => by dsimp; split <;> norm_num,by simp⟩
  if h : |r| ≤ 1 then
    (⟨fun a => (if a=i then (1+r)/2 else 0) + (if a=j then (1-r)/2 else 0),
      fun a => by
        have := abs_le.mp h
        dsimp only
        split <;> split <;> linarith,
      by simp [sum_add_distrib];ring⟩,col)
  else (col,col)

theorem coin_mean (hn : 2 ≤ n) {r : ℝ} (hr : |r| ≤ 1) (f : Cell n → ℝ) :
    E (move (publicCoin hn r)) f =
      (1+r)/2 * f (headRow hn,headRow hn) +
      (1-r)/2 * f (tailRow hn,headRow hn) := by
  simp only [publicCoin,dif_pos hr,E,move,Fintype.sum_prod_type]
  simp [mul_ite,ite_mul,add_mul,sum_add_distrib]

def decode (hn : 2 ≤ n) : Past n → Option (Cell n × ℝ) × Past n
  | [] => (none,[])
  | (c,r)::h =>
    match decode hn h with
    | (none,a) => (some (c,r),a)
    | (some (d,_),a) => (none,(d,if c.1 = headRow hn then 1 else -1)::a)

def expandedAlg (hn : 2 ≤ n) (alg : Strategy n) : Strategy n := fun h =>
  match decode hn h with
  | (none,a) => alg a
  | (some (_,r),_) => publicCoin hn r

theorem integrate_sign {μ : Measure ℝ} [IsProbabilityMeasure μ] {m x y : ℝ}
    (hi : Integrable (fun a => a) μ) (hm : (∫ a, a ∂μ) = m)
    (f : ℝ → ℝ) (h : ∀ᵐ a ∂μ, f a = (1+a)/2*x + (1-a)/2*y) :
    (∫ a, f a ∂μ) = (1+m)/2*x + (1-m)/2*y := by
  have e : f =ᵐ[μ] (fun a => ((x-y)/2)*a + (x+y)/2) := by
    filter_upwards [h] with a ha
    rw [ha]
    ring
  rw [integral_congr_ae e,integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul,hm,integral_const,probReal_univ,one_smul]
  ring

variable [NeZero n]

theorem expanded_at (hn : 2 ≤ n) (alg : Strategy n) (M : Loss n) (s : ℝ)
    (K : Past n → Cell n → Measure ℝ) (hk : Valid M K) (b : ℕ) (h a : Past n)
    (hd : decode hn h = (none,a)) :
    rawScore (expandedAlg hn alg) M s K (2*b) h = scoreSign alg M s b a := by
  induction b generalizing h a with
  | zero => simp [rawScore,scoreSign,expandedAlg,hd]
  | succ b ih =>
    have eh : expandedAlg hn alg h = alg a := by simp only [expandedAlg,hd]
    rw [Nat.mul_succ,rawScore,eh,scoreSign]
    apply congrArg (E (move (alg a)))
    funext c
    obtain ⟨prob,bd,hi,hm⟩ := hk h c
    let : IsProbabilityMeasure (K h c) := prob
    apply integrate_sign hi hm
    filter_upwards [bd] with r hr
    have first : decode hn ((c,r)::h) = (some (c,r),a) := by rw [decode,hd]
    have toss : expandedAlg hn alg ((c,r)::h) = publicCoin hn r := by
      simp only [expandedAlg,first]
    rw [rawScore,toss,coin_mean hn hr]
    have same (u : Cell n) :
        (∫ y, rawScore (expandedAlg hn alg) M s K (2*b) ((u,y)::(c,r)::h) ∂K ((c,r)::h) u) =
        scoreSign alg M s b ((c,if u.1 = headRow hn then 1 else -1)::a) := by
      let := (hk ((c,r)::h) u).1
      have hz (y : ℝ) :
          rawScore (expandedAlg hn alg) M s K (2*b) ((u,y)::(c,r)::h) =
          scoreSign alg M s b ((c,if u.1 = headRow hn then 1 else -1)::a) := by
        apply ih
        rw [decode,first]
      simp only [hz,integral_const,probReal_univ,one_smul]
    have neq : tailRow hn ≠ headRow hn := by
      intro e
      have := congrArg Fin.val e
      exact Nat.one_ne_zero this
    rw [same,same,if_pos rfl,if_neg neq]

theorem expanded (hn : 2 ≤ n) (alg : Strategy n) :
    ∃ altAlg : Strategy n, ∀ (M : Loss n) (s : ℝ) (K : Past n → Cell n → Measure ℝ),
      Valid M K → ∀ b : ℕ, rawScore altAlg M s K (2*b) [] = scoreSign alg M s b [] := by
  exact ⟨expandedAlg hn alg,fun M s K hk b => expanded_at hn alg M s K hk b [] [] rfl⟩

#print axioms coin_mean
#print axioms integrate_sign
#print axioms expanded
end
end Review.Manuscript.Observed
