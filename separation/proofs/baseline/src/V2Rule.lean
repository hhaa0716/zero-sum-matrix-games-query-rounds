import V2Tree
import FirstReadNormalForm

namespace Matched
open Finset Paper01 Paper01.Adaptive Paper01.FirstReadNormalForm
noncomputable section
variable {n : ℕ}
def Knows (S : Finset (Cell n)) (B A : Board n) := ∀ i ∈ S, B i = A i

/-- Read a batch serially. If a previously read address occurs, its value is
already known. Only a genuinely new address can use up the remaining cap. -/
theorem block (l : List (Cell n)) (S : Finset (Cell n)) (B : Board n) (N : ℕ)
    (K : Board n → ℕ → DT n)
    (hK : ∀ C q, Ok (S ∪ l.toFinset) q (K C q)) :
    ∃ t : DT n, Ok S N t ∧ ∀ A, Knows S B A → (S ∪ l.toFinset).card ≤ S.card+N →
      ∃ C, Knows (S ∪ l.toFinset) C A ∧
        eval t A = eval (K C (S.card+N-(S ∪ l.toFinset).card)) A := by
  induction l generalizing N S B with
  | nil =>
    simp only [List.toFinset_nil,Finset.union_empty] at *
    exact ⟨_,hK B N,fun _ hk _ => ⟨B,hk,by rw [Nat.add_sub_cancel_left]⟩⟩
  | cons c l ih =>
    have he : S ∪ (c::l).toFinset = insert c S ∪ l.toFinset := by ext; simp
    rw [he] at hK ⊢
    by_cases hc : c ∈ S
    · rw [insert_eq_of_mem hc] at hK ⊢
      exact ih S B N hK
    have cnt : (insert c S).card = S.card + 1 := card_insert_of_notMem hc
    cases N with
    | zero =>
      refine ⟨.done 0,.done (by norm_num),?_⟩
      intro A _ bad
      have := card_le_card (subset_union_left (s₁:=insert c S) (s₂:=l.toFinset))
      omega
    | succ N =>
      choose T ok valid using fun b : Bool => ih (insert c S) (Function.update B c b) N hK
      refine ⟨.read c (T true) (T false),.read hc (ok true) (ok false),?_⟩
      intro A k cap
      have known : Knows (insert c S) (Function.update B c (A c)) A := by
        intro j hj
        by_cases h : j=c
        · subst j; simp
        · rw [Function.update_of_ne h];exact k j ((mem_insert.mp hj).resolve_left h)
      obtain ⟨C,hC,e⟩ := valid (A c) A known (by omega)
      refine ⟨C,hC,?_⟩
      rw [show S.card + (N+1) = (insert c S).card+N by omega]
      rw [eval,← e];cases A c <;> rfl

abbrev Hist (n : ℕ) := Transcript (Cell n) ℚ
abbrev RuleB (n : ℕ) := Rule (Cell n) ℚ
def bit (A : Board n) (c : Cell n) : ℚ := if A c then 1 else 0
def history (ask : RuleB n) (k : ℕ) (A : Board n) := run ask (fun _ => bit A) k
def extendH (tr : Hist n) (l : List (Cell n)) (A : Board n) :=
  (l.map (fun c => (c,bit A c))) :: tr

theorem addrExtend (tr : Hist n) (l : List (Cell n)) (A : Board n) :
    addresses (extendH tr l A) = addresses tr ∪ l.toFinset := by
  simp [extendH,addresses,Function.comp_def]

theorem extendAgree (tr : Hist n) (l : List (Cell n)) {B A : Board n}
    (h : Knows (addresses tr ∪ l.toFinset) B A) :
    extendH tr l B = extendH tr l A := by
  unfold extendH
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [bit,h c (mem_union_right _ (List.mem_toFinset.mpr hc))]

theorem batches (ask : RuleB n) (k N : ℕ) (K : Hist n → Board n → ℕ → DT n)
    (hK : ∀ h B q, Ok (addresses h) q (K h B q)) :
    ∃ t : DT n, Ok ∅ N t ∧ ∀ A,
      let h := history ask k A
      (addresses h).card ≤ N →
        ∃ C, Knows (addresses h) C A ∧ eval t A = eval (K h C (N-(addresses h).card)) A := by
  induction k generalizing K with
  | zero =>
    let B : Board n := fun _ => false
    refine ⟨_,hK [] B N,fun A _ => ⟨B,?_,?_⟩⟩
    · simp [history,run,Knows,addresses]
    · simp [history,run,addresses]
  | succ k ih =>
    have next (tr : Hist n) (B : Board n) (q : ℕ) :=
      block (ask k tr) (addresses tr) B q (fun C => K (extendH tr (ask k tr) C) C)
        (fun C j => by rw [← addrExtend tr (ask k tr) C]; exact hK _ _ _)
    choose F safe runF using next
    obtain ⟨t,ok,hit⟩ := ih F safe
    refine ⟨t,ok,?_⟩
    intro A
    let tr := history ask k A
    change (addresses (extendH tr (ask k tr) A)).card ≤ N → _
    rw [addrExtend]
    intro valid
    have small : (addresses tr).card ≤ N :=
      (card_le_card subset_union_left).trans valid
    obtain ⟨B,b,e⟩ := hit A small
    obtain ⟨C,c,g⟩ := runF tr B (N-(addresses tr).card) A b (by omega)
    change ∃ C, Knows (addresses (extendH tr (ask k tr) A)) C A ∧
      eval t A = eval (K (extendH tr (ask k tr) A) C (N-(addresses (extendH tr (ask k tr) A)).card)) A
    rw [addrExtend]
    refine ⟨C,c,e.trans ?_⟩
    rw [extendAgree tr _ c, Nat.add_sub_of_le small] at g
    exact g

theorem truncate (ask : RuleB n) (k N : ℕ) (f : Hist n → ℝ) (hf : ∀ h, |f h| ≤ 1) :
    ∃ t : DT n, Ok ∅ N t ∧ ∀ A, (addresses (history ask k A)).card ≤ N →
      eval t A = f (history ask k A) := by
  obtain ⟨t,ok,e⟩ := batches ask k N (fun h _ _ => .done (f h)) (fun h _ _ => .done (hf h))
  exact ⟨t,ok,fun A h => (e A h).choose_spec.2⟩

#print axioms block
#print axioms truncate
end
end Matched

