import RankCheck.OnePayoff
import AdaptiveTranscript

open Paper01.Adaptive
namespace RankCheck.TwoLines
open scoped Classical
noncomputable section
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Hist (n : ℕ) := Transcript (Cell n) ℚ
variable {n : ℕ} [NeZero n]

def readEntry (t : Hist n) (x : Cell n) : ℚ :=
  if h : ∃ z : ℚ, (x,z) ∈ t.flatten then Classical.choose h else 0

def ids (o : Fin n) : List (Cell n) :=
  (Finset.univ : Finset (Fin n)).toList.map (fun i => (i,o))
def other (a o : Fin n) : List (Cell n) :=
  ((Finset.univ : Finset (Fin n)).erase o).toList.map (fun j => (a,j))

def argmax (f : Fin n → ℚ) : Fin n :=
  Classical.choose (Finset.univ.exists_max_image f Finset.univ_nonempty)
theorem le_argmax (f : Fin n → ℚ) (i : Fin n) : f i ≤ f (argmax f) :=
  (Classical.choose_spec (Finset.univ.exists_max_image f Finset.univ_nonempty)).2 i (by simp)
def argmin (f : Fin n → ℚ) : Fin n := argmax (fun i => -f i)
theorem argmin_le (f : Fin n → ℚ) (i : Fin n) : f (argmin f) ≤ f i := by
  have h := le_argmax (fun k => -f k) i
  simpa [argmin] using h

def bestRow (o : Fin n) (t : Hist n) := argmax fun i => readEntry t (i,o)
def ask (o : Fin n) : Rule (Cell n) ℚ
  | 0, _ => ids o
  | 1, t => other (bestRow o t) o
  | _+2, _ => []
def demo (A : Fin n → Fin n → ℚ) (o : Fin n) (s : ℕ) :=
  run (ask o) (fun _ (x : Cell n) => A x.1 x.2) s

private theorem consistent (A : Fin n → Fin n → ℚ) (o : Fin n) (s : ℕ)
    {x : Cell n} {z : ℚ} (h : (x,z) ∈ (demo A o s).flatten) : z = A x.1 x.2 := by
  induction s with
  | zero => simp [demo,run] at h
  | succ s ih =>
    simp only [demo, run,List.flatten_cons,List.mem_append,List.mem_map] at h
    rcases h with ⟨p,_,heq⟩ | prior
    · cases heq
      rfl
    · exact ih prior

private theorem known (A : Fin n → Fin n → ℚ) (o : Fin n) (s : ℕ) (x : Cell n)
    (h : (x,A x.1 x.2) ∈ (demo A o s).flatten) : readEntry (demo A o s) x = A x.1 x.2 := by
  have he : ∃ z : ℚ, (x,z) ∈ (demo A o s).flatten := ⟨_,h⟩
  rw [readEntry,dif_pos he]
  exact consistent A o s (Classical.choose_spec he)

private theorem first_mem (A : Fin n → Fin n → ℚ) (o i : Fin n) :
    ((i,o), A i o) ∈ (demo A o 1).flatten := by
  simp [demo,run,ask,ids]

theorem first_is (A : Fin n → Fin n → ℚ) (o : Fin n) :
    bestRow o (demo A o 1) = argmax (fun i => A i o) := by
  unfold bestRow
  congr 1
  funext i
  exact known A o 1 (i,o) (first_mem A o i)

private theorem old (A : Fin n → Fin n → ℚ) (o : Fin n) {p : Cell n × ℚ}
    (hp : p ∈ (demo A o 1).flatten) : p ∈ (demo A o 2).flatten := by
  exact List.mem_append_right _ hp

theorem col_second (A : Fin n → Fin n → ℚ) (o i : Fin n) :
    readEntry (demo A o 2) (i,o) = A i o := known A o 2 _ (old A o (first_mem A o i))

private theorem first_final (A : Fin n → Fin n → ℚ) (o : Fin n) :
    bestRow o (demo A o 2) = argmax (fun i => A i o) := by
  unfold bestRow
  congr 1
  funext i
  exact col_second A o i

theorem row_second (A : Fin n → Fin n → ℚ) (o k : Fin n) :
    let a := argmax (fun i => A i o)
    readEntry (demo A o 2) (a,k) = A a k := by
  dsimp only
  by_cases he : k=o
  · subst k
    exact col_second A o _
  apply known
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(_,k),?_,rfl⟩
  change (_,k) ∈ other (bestRow o (demo A o 1)) o
  rw [first_is]
  simp [other,he]

structure Output (n : ℕ) where
  row : Fin n
  col : Fin n
  lo : ℚ
  hi : ℝ

def decoder (δ : ℝ) (o : Fin n) (t : Hist n) : Output n :=
  let a := bestRow o t
  let j := argmin fun k => readEntry t (a,k)
  let M : ℝ := readEntry t (a,o)
  let L : ℚ := readEntry t (a,j)
  if M - (L:ℝ) ≤ 4*δ then ⟨a,o,L,M⟩ else ⟨a,j,L,(L:ℝ)+4*δ⟩

theorem count (A : Fin n → Fin n → ℚ) (o : Fin n) :
    queryCount (demo A o 2) = 2*n-1 := by
  have hn : 0<n := NeZero.pos n
  simp [demo,run,queryCount,ask,ids,other,Finset.card_erase_of_mem]
  omega

def oracleResult (A : Fin n → Fin n → ℚ) (δ : ℝ) (o : Fin n) : Output n :=
  let a := argmax (fun i => A i o)
  let j := argmin (A a)
  let M : ℝ := A a o
  let L := A a j
  if M - (L:ℝ) ≤ 4*δ then ⟨a,o,L,M⟩ else ⟨a,j,L,(L:ℝ)+4*δ⟩

theorem decoded (A : Fin n → Fin n → ℚ) (δ : ℝ) (o : Fin n) :
    decoder δ o (demo A o 2) = oracleResult A δ o := by
  simp only [decoder, oracleResult, first_final, row_second]

def Certified (A : Fin n → Fin n → ℚ) (δ : ℝ) (z : Output n) : Prop :=
  (∀ k, z.lo ≤ A z.row k) ∧ (∀ i, (A i z.col : ℝ) ≤ z.hi) ∧
  0 ≤ z.hi - z.lo ∧ z.hi - z.lo ≤ 4*δ

/-- The same fixed query rule works for every hidden witness; each returned
pure action gives its respective endpoint against every opposing action. -/
theorem run_certified (A : Fin n → Fin n → ℚ) (δ : ℝ) (hδ : 0 ≤ δ)
    (o : Fin n) (hpos : ∀ i j, 0 ≤ A i j)
    (hB : ∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ ∀ i j, |(A i j:ℝ)-B i j| ≤ δ) :
    queryCount (demo A o 2) = 2*n-1 ∧ Certified A δ (decoder δ o (demo A o 2)) := by
  refine ⟨count A o, ?_⟩
  rw [decoded]
  obtain ⟨B,hr,he⟩ := hB
  let a := argmax (fun i => A i o)
  let j := argmin (A a)
  have hm (i : Fin n) : A i o ≤ A a o := le_argmax (fun u => A u o) i
  have hl (k : Fin n) : A a j ≤ A a k := argmin_le _ _
  have hm' (i : Fin n) : (A i o : ℝ) ≤ A a o := by exact_mod_cast hm i
  have hl' (k : Fin n) : (A a j : ℝ) ≤ A a k := by exact_mod_cast hl k
  have hg := RankCheck.OnePayoff.width_gap_of_rank (A := (fun i j => (A i j : ℝ))) hδ
    (fun i k => by exact_mod_cast hpos i k) he hr o a j hm' hl'
  change Certified A δ (if (A a o:ℝ) - (A a j:ℝ) ≤ 4*δ
    then ⟨a,o,A a j,A a o⟩ else ⟨a,j,A a j,(A a j:ℝ)+4*δ⟩)
  split_ifs with h
  · exact ⟨hl,hm',sub_nonneg.mpr (hl' o),h⟩
  · have col (i : Fin n) : (A i j:ℝ) ≤ (A a j:ℝ)+4*δ := by
      simpa only [if_neg h] using hg i j
    refine ⟨hl,col,?_,?_⟩ <;> dsimp <;> linarith

end
end RankCheck.TwoLines
