import J5Bayes

namespace Matched.Center
open Finset Real Posterior
noncomputable section
variable {n q : ℕ} {S : Finset (Cell n)} {θ r x b σ : ℝ} {i : Fin n} {v : Row n} {c : Cell n}

structure Scale (θ r : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1/4
  radius : 0 < r
  short : r ≤ 1/8

def probBit (θ : ℝ) (u : Row n) (a : Marks n) (c : Cell n) : ℝ :=
  (1+(if a c.2 then u c.1 else F θ * u c.1))/2
def bits (θ : ℝ) (u : Row n) (a : Marks n) := Law.joint (fun c => coin (probBit θ u a c))
def pay (θ : ℝ) (u : Row n) (f : Board n → ℝ) :=
  (marks n θ).E fun a => (bits θ u a).E f

theorem Scale.ctrl (H : Scale θ r) (hb : |b| ≤ r) :
    0 < 1+b ∧ 0 < 1+F θ*b ∧ 1+F θ*b ≤ 2 ∧ 1+b ≤ 2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  obtain ⟨fl,fh⟩ := F_bound H.pos H.small
  have hu := H.short
  refine ⟨by linarith,?_,?_,by linarith⟩ <;> nlinarith

theorem Scale.prob (H : Scale θ r) {u : Row n} (a : Marks n) (hc : |u c.1| ≤ r) :
    0 ≤ probBit θ u a c ∧ probBit θ u a c ≤ 1 := by
  obtain ⟨a',b',d,e⟩ := H.ctrl hc
  unfold probBit; split <;> constructor <;> linarith

theorem branch (H : Scale θ r) {u : Row n} (a : Marks n) {l t : DT n}
    (hl : Ok (insert c S) q l) (ht : Ok (insert c S) q t) (hc : |u c.1| ≤ r) :
    (bits θ u a).E (eval (.read c l t)) =
      probBit θ u a c * (bits θ u a).E (eval l) +
      (1-probBit θ u a c) * (bits θ u a).E (eval t) := by
  have hv := H.prob a hc
  unfold bits
  rw [Law.fresh _ c,← Law.smul,← Law.smul,← Law.add]
  congr 1
  funext A
  rw [coin_e hv.1 hv.2]
  simp only [eval,Function.update_self,if_true,Bool.false_eq_true,if_false,
    hl.invariant (mem_insert_self c S),ht.invariant (mem_insert_self c S)]

structure Node (n : ℕ) where
  d : ℝ
  Y : Row n
  Z : Row n
  U : Row n

namespace Node
variable {D D' : Node n}

structure Ready (D : Node n) (i : Fin n) (S : Finset (Cell n)) : Prop where
  dd : 0 < D.d
  yy : ∀ j, 0 < D.Y j
  zz : ∀ j, 0 < D.Z j
  uu : ∀ j, |D.U j| ≤ 1
  fresh : ∀ j, (i,j) ∉ S → D.U j = 0

def y (D : Node n) (x : ℝ) (j : Fin n) := D.Y j * (1+D.U j*x)
def z (D : Node n) (θ x : ℝ) (j : Fin n) := D.Z j * (1+F θ*(D.U j*x))
def term (D : Node n) (θ x : ℝ) (j : Fin n) := θ * D.y x j + (1-θ) * D.z θ x j
def w (D : Node n) (θ x : ℝ) (j : Fin n) := θ * D.y x j / D.term θ x j
def mass (D : Node n) (θ x : ℝ) := D.d * ∏ j, D.term θ x j
def raw (D : Node n) (θ x : ℝ) (a : Marks n) :=
  D.d * ∏ j, if a j then D.y x j else D.z θ x j

theorem averaged (D : Node n) (H : Scale θ r) (x : ℝ) :
    (marks n θ).E (D.raw θ x) = D.mass θ x := by
  unfold marks raw mass term
  rw [Law.smul,Law.independent _ (fun i (b : Bool) => if b then D.y x i else D.z θ x i)]
  simp only [coin_e H.pos.le (by linarith [H.small] : θ ≤ 1), if_true, Bool.false_eq_true, if_false]

theorem Ready.pos (R : D.Ready i S) (H : Scale θ r) (hx : |x| ≤ r) (j : Fin n) :
    0 < D.term θ x j ∧ Valid (D.w θ x j) := by
  have small : |D.U j*x| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg x) (R.uu j)).trans hx
  have yy := mul_pos H.pos (mul_pos (R.yy j) (H.ctrl small).1)
  have zz := mul_pos (show 0 < 1-θ by linarith [H.small]) (mul_pos (R.zz j) (H.ctrl small).2.1)
  unfold w term y z
  exact ⟨add_pos yy zz, (div_pos yy (add_pos yy zz)).le, (div_le_one (add_pos yy zz)).mpr (by linarith)⟩

theorem Ready.mass (R : D.Ready i S) (H : Scale θ r) (hx : |x| ≤ r) :
    0 ≤ D.mass θ x := mul_nonneg R.dd.le (prod_nonneg fun j _ => (R.pos H hx j).1.le)

def push (D : Node n) (θ : ℝ) (i : Fin n) (v : Row n) (c : Cell n) (σ : ℝ) : Node n :=
  if c.1 = i then ⟨D.d/2, D.Y, D.Z, Function.update D.U c.2 σ⟩
  else ⟨D.d/2, Function.update D.Y c.2 (D.Y c.2 * (1+σ*v c.1)),
    Function.update D.Z c.2 (D.Z c.2 * (1+F θ*(σ*v c.1))), D.U⟩

theorem Ready.pushOK (R : D.Ready i S) (H : Scale θ r) (hv : ∀ j, |v j| ≤ r)
    (c : Cell n) (hs : |σ| = 1) :
    (D.push θ i v c σ).Ready i (insert c S) := by
  have dd := half_pos R.dd
  have h := H.ctrl (show |σ * v c.1| ≤ r by rw [abs_mul,hs,one_mul];exact hv _)
  unfold push
  split
  next eq =>
    refine ⟨dd,R.yy,R.zz,?_,?_⟩
    · intro j;by_cases a : j = c.2
      · simp [a,hs]
      · simpa [a] using R.uu j
    · intro j hj
      have ne : j ≠ c.2 := by rintro rfl;exact hj (by simp [←eq])
      change Function.update D.U c.2 σ j = 0
      rw [Function.update_of_ne ne]
      exact R.fresh j (fun a => hj (mem_insert_of_mem a))
  next =>
    refine ⟨dd,?_,?_,R.uu,fun j hj => R.fresh j (fun a => hj (mem_insert_of_mem a))⟩
    · intro j; by_cases a : j = c.2
      · simpa [a] using mul_pos (R.yy c.2) h.1
      · simpa [a] using R.yy j
    · intro j; by_cases a : j = c.2
      · simpa [a] using mul_pos (R.zz c.2) h.2.1
      · simpa [a] using R.zz j

structure Jump (D D' : Node n) (θ x : ℝ) (j : Fin n) (b : ℝ) : Prop where
  dd : D'.d = D.d/2
  yy : D'.y x j = D.y x j * (1+b)
  zz : D'.z θ x j = D.z θ x j * (1+F θ*b)
  rest : ∀ k ≠ j, D'.y x k = D.y x k ∧ D'.z θ x k = D.z θ x k

theorem Ready.jump (R : D.Ready i S) (hc : c ∉ S) (θ x : ℝ) (v : Row n) (σ : ℝ) :
    Jump D (D.push θ i v c σ) θ x c.2 (σ * Function.update v i x c.1) := by
  unfold push
  split
  next eq =>
    have fresh := R.fresh c.2 (by rw [←eq];exact hc)
    refine ⟨rfl,?_,?_,fun k hk => ?_⟩
    · simp [y,fresh,eq]
    · simp [z,fresh,eq]
    · simp [y,z,hk]
  next ne =>
    refine ⟨rfl,?_,?_,fun k hk => ?_⟩
    · simp [y,ne];ring
    · simp [z,ne];ring
    · simp [y,z,hk]

variable {j : Fin n}
theorem Jump.rawEq (J : Jump D D' θ x j b) (a : Marks n) :
    D'.raw θ x a = D.raw θ x a * ((1+(if a j then b else F θ*b))/2) := by
  let g (A : Node n) (k : Fin n) := if a k then A.y x k else A.z θ x k
  have eq : ∏ k ∈ univ.erase j, g D' k = ∏ k ∈ univ.erase j, g D k := by
    apply prod_congr rfl
    intro k hk
    obtain ⟨Y,Z⟩ := J.rest k (mem_erase.mp hk).1
    simp [g,Y,Z]
  change D'.d * (∏ k, g D' k) = D.d * (∏ k, g D k) * _
  rw [J.dd,← prod_erase_mul _ (g D') (mem_univ j),
      ← prod_erase_mul _ (g D) (mem_univ j),eq]
  cases ha : a j <;> simp [g,ha,J.yy,J.zz] <;> ring

#print axioms Ready.jump
#print axioms Jump.rawEq
end Node
end
end Matched.Center