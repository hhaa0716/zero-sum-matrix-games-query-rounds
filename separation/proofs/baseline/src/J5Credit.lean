import J5Execute
namespace Review.Engine.Paired
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch
open scoped Classical
noncomputable section
variable {n J m M K N T t b : ℕ} {s e q η H : ℝ}

variable {A : Board n}

theorem avg_approx (hK : 0<K) (h : ∀ c,A c ∈ Set.Icc (0:ℚ) 1) (f : Path n K) :
    center (board (grid K A)) f ≤ center A f ∧
    center A f ≤ center (board (grid K A)) f + 1/K := by
  have p := uniform_prob hK
  refine ⟨E_mono p (fun j => (approx hK h (f j).1 (f j).2).1),?_⟩
  unfold center
  rw [← E_const p (1/(K:ℝ)),← E_add]
  exact E_mono p (fun j => (approx hK h (f j).1 (f j).2).2)

theorem transfer (hK : 0<K) (h : ∀ c,A c ∈ Set.Icc (0:ℚ) 1) (f : Path n K)
    (i : Label n) : dev A f i ≤ dev (board (grid K A)) f i + 1/K := by
  obtain ⟨b,i⟩ := i
  have z := avg_approx hK h f
  cases b
  · rw [col_dev hK,col_dev hK]
    have le : E (uniform K) (fun j => realGame (board (grid K A)) (f j).1 i) ≤
        E (uniform K) (fun j => realGame A (f j).1 i) :=
      E_mono (uniform_prob hK) (fun j => (approx hK h (f j).1 i).1)
    linarith
  · rw [row_dev,row_dev]
    have le : E (uniform K) (fun j => realGame A i (f j).2) ≤
        E (uniform K) (fun j => realGame (board (grid K A)) i (f j).2)+1/K :=
      (avg_approx hK h (fun j => (i,(f j).2))).2
    linarith

def credit (T K t : ℕ) (W : Weights n) (i : Label n) := token T K t W i + (t:ℝ)/K

theorem credit_nn {W : Weights n} (h : Healthy W) (i : Label n) :
    0 ≤ credit T K t W i := by
  have := log_nonneg (h.1 i)
  unfold credit token
  positivity

theorem credit_top {W : Weights n} (h : Healthy W)
    (hn : 0<n) (ht : 0<T) (hK : 0<K) (sz : K=size n T) (hl : t≤T) (i : Label n) :
    credit T K t W i ≤ 1/8 := by
  have np : 0 < (n:ℝ) := by positivity
  have hi : W i ≤ ∑ j,W j := single_le_sum (fun j _ => zero_le_one.trans (h.1 j)) (mem_univ i)
  have top : ∑ j,W j < (n:ℝ)^4 := (div_lt_one (by positivity)).mp h.2
  have l := log_le_log (zero_lt_one.trans_le (h.1 i)) (hi.trans top.le)
  rw [Real.log_pow] at l
  have pt : 0 < (T:ℝ) := by positivity
  have hb : T*log (2*n:ℝ) ≤ (length n T:ℝ) := Nat.le_ceil _
  rw [log_mul (by norm_num) np.ne'] at hb
  have q : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have sz' : (K:ℝ)=2048*(length n T:ℝ) := by rw [sz,size];push_cast;rfl
  have hl' : (t:ℝ) ≤ T := by exact_mod_cast hl
  have u : log (W i) * (32*T:ℝ)/K + (t:ℝ)/K ≤ 1/16 := by
    rw [← add_div,div_le_iff₀ (by positivity)]
    push_cast at l
    linarith only [mul_le_mul_of_nonneg_right l pt.le,
      mul_le_mul_of_nonneg_right q pt.le,hb,sz',hl',pt]
  have v : (t:ℝ)/(16*T:ℝ) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl']
  unfold credit token
  linarith

#print axioms credit_top
#print axioms transfer
end
end Review.Engine.Paired