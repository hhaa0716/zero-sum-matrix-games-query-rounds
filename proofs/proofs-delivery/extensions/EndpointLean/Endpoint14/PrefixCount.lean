import Endpoint14.AddressBridge
import Endpoint14.FrontFiber

/-! Count actual hidden-bucket hits on each pre-batch prefix of the
three-entry dictionary distribution, with independently uniform row slots
and letters. Both choices of the terminal bit use the same exceptional set. -/
namespace Endpoint14.AssembleFiber

open scoped Classical BigOperators

private theorem list_charge {World Cell : Type*} (s : Finset World)
    (factor : ℕ) (hit : Cell → World → Prop)
    (single : ∀ q, (s.filter (hit q)).card * factor ≤ s.card)
    (qs : List Cell) :
    (s.filter (fun w => ∃ q ∈ qs, hit q w)).card * factor ≤ s.card * qs.length := by
  classical
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have split :
        s.filter (fun w => ∃ t ∈ q :: qs, hit t w) =
        s.filter (hit q) ∪ s.filter (fun w => ∃ t ∈ qs, hit t w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hw,t,ht,hm⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl ⟨hw,hm⟩
        · exact Or.inr ⟨hw,t,ht,hm⟩
      · rintro (⟨hw,hm⟩ | ⟨hw,t,ht,hm⟩)
        · exact ⟨hw,q,List.mem_cons_self,hm⟩
        · exact ⟨hw,t,List.mem_cons_of_mem q ht,hm⟩
    rw [split]
    calc
      _ ≤ ((s.filter (hit q)).card +
          (s.filter (fun w => ∃ t ∈ qs, hit t w)).card) * factor :=
        Nat.mul_le_mul_right factor (Finset.card_union_le _ _)
      _ ≤ s.card + s.card * qs.length := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (single q) ih
      _ = s.card * (q :: qs).length := by simp [Nat.mul_succ, Nat.add_comm]

/-- A history key fixes the entire batch. Each slot is charged against its
own history fiber. Repeated addresses count toward the batch length. -/
theorem batch_charge {World K Cell : Type*} [Fintype World] [Fintype K]
    (key : World → K) (batch : K → List Cell) (hit : Cell → World → Prop)
    (factor : ℕ)
    (single : ∀ k q,
      ((Finset.univ.filter (fun w : World => key w = k)).filter (hit q)).card * factor ≤
        (Finset.univ.filter (fun w : World => key w = k)).card) :
    (Finset.univ.filter (fun w : World => ∃ q ∈ batch (key w), hit q w)).card * factor ≤
      ∑ w : World, (batch (key w)).length := by
  classical
  let bad := Finset.univ.filter (fun w : World => ∃ q ∈ batch (key w), hit q w)
  let fiber (k : K) := Finset.univ.filter (fun w : World => key w = k)
  change bad.card * factor ≤ _
  have part : bad.card = ∑ k : K, (bad.filter (fun w => key w = k)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have restrict (k : K) : bad.filter (fun w => key w = k) =
      (fiber k).filter (fun w => ∃ q ∈ batch k, hit q w) := by
    ext w
    simp only [bad, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hh,hk⟩
      exact ⟨hk,hk ▸ hh⟩
    · rintro ⟨hk,hh⟩
      exact ⟨hk.symm ▸ hh,hk⟩
  rw [part, Finset.sum_mul]
  calc
    _ ≤ ∑ k : K, (fiber k).card * (batch k).length := by
      apply Finset.sum_le_sum
      intro k _
      rw [restrict]
      exact list_charge (fiber k) factor hit (single k) (batch k)
    _ = ∑ k : K, ∑ _w ∈ fiber k, (batch k).length := by
      simp
    _ = _ := Finset.sum_fiberwise' Finset.univ key (fun k => (batch k).length)

end Endpoint14.AssembleFiber

namespace Endpoint14.PrefixCount

open TreeWeights TreeDual WordFamily AddressBridge
open Paper01.FrontFiber
open scoped Classical

noncomputable section

abbrev Index (a k : ℕ) := Fin (2^a*(k+1)) ⊕ (Fin (2^a) × Fin (k+1))

local instance (priority := high) {a k : ℕ} : DecidableEq (Index a k) :=
  fun x y => Classical.propDecidable (x = y)

def alphabet {a k : ℕ} (R m : ℕ) : Index a k → Type
  | .inl _ => Fin R
  | .inr _ => Fin m

instance {a k R m : ℕ} (j : Index a k) : Fintype (alphabet R m j) := by
  cases j <;> exact Fin.fintype _

abbrev World (a k R m : ℕ) := (j : Index a k) → alphabet R m j
abbrev Slot (a k m R : ℕ) := Address a (2^a*(k+1)) R × ColumnsFor a (Word (k+1) m)

def known {a k : ℕ} (round : ℕ) : Finset (Index a k) :=
  Finset.univ.filter (fun j => (match j with
    | .inl t => t.val+1
    | .inr (p,d) => p.val*(k+1)+d.val) < round)

def secret {a k R m : ℕ} (w : World a k R m) (p : Fin (2^a)) : Word (k+1) m :=
  fun d => w (.inr (p,d))

noncomputable def actual {a k R m : ℕ} (w : World a k R m) (b : Bool)
    (q : Slot a k m R) : ℚ :=
  placeRows (placement (fun t => w (.inl t)))
    (fun r c => boardFor b r (compressColumns (secret w) c)) q.1 q.2

def hiddenHit {a k R m : ℕ} (round : ℕ) (q : Slot a k m R) (w : World a k R m) : Prop :=
  match q.1 with
  | .inr (.inr (t,_)) => round < t.val+1 ∧ ∃ b, actual w b q ≠ 0
  | _ => False

private theorem no_hits {a k R m : ℕ} (round : ℕ) (v : World a k R m)
    (q : Slot a k m R) (none : ∀ w, ¬hiddenHit round q w) :
    (Finset.univ.filter (fun w => KeyEq (known round) w v ∧ hiddenHit round q w)).card *
      (R*m) ≤ (Finset.univ.filter fun w => KeyEq (known round) w v).card := by
  simp [none]

/-- On the full fiber of the disclosed coordinates, the number of worlds
with a true-board exception at this particular address is at most its
cardinality divided by Rm. Conditional success in earlier rounds is absent. -/
theorem one_address {a k R m : ℕ} (round : ℕ) (v : World a k R m) (q : Slot a k m R) :
    (Finset.univ.filter (fun w => KeyEq (known round) w v ∧ hiddenHit round q w)).card *
      (R*m) ≤ (Finset.univ.filter fun w => KeyEq (known round) w v).card := by
  classical
  rcases q with ⟨n | (g | ⟨t,u⟩),c⟩
  · exact no_hits round v _ (fun _ => id)
  · exact no_hits round v _ (fun _ => id)
  rcases c with cal | (g | ⟨p,word⟩)
  · apply no_hits
    rintro w ⟨_,b,h⟩
    obtain ⟨p',w',e,_⟩ := dictionary_hit b _ _ t u (.inl cal) h
    contradiction
  · apply no_hits
    rintro w ⟨_,b,h⟩
    obtain ⟨p',w',e,_⟩ := dictionary_hit b _ _ t u (.inr (.inl g)) h
    simp at e
  let i : Index a k := .inl t
  let j : Index a k := .inr (p,testedLetter p t)
  let q : Slot a k m R := (.inr (.inr (t,u)), .inr (.inr (p,word)))
  have witness (w : World a k R m) (h : hiddenHit round q w) :
      w i = u ∧ w j = word (testedLetter p t) ∧
      round < t.val+1 ∧ t.val ≤ p.val*(k+1)+(testedLetter p t).val := by
    obtain ⟨future,b,nz⟩ := h
    obtain ⟨hr,hl,ht⟩ := simultaneous_hit b (fun t' => w (.inl t')) (secret w) p word t u nz
    exact ⟨hr,hl.symm,future,ht⟩
  by_cases ex : ∃ w, hiddenHit round q w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨_,_,fr,late⟩ := witness w hw
    have hi : i ∉ known round := by simp [known,i]; omega
    have hj : j ∉ known round := by simp [known,j]; omega
    have distinct : i ≠ j := by simp [i,j]
    have count := card_two (known round) v hi hj distinct (u : alphabet R m i)
      (word (testedLetter p t) : alphabet R m j)
    have cr : Fintype.card (alphabet R m i) = R := Fintype.card_fin _
    have cm : Fintype.card (alphabet R m j) = m := Fintype.card_fin _
    rw [cr,cm] at count
    apply le_trans _ count.le
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro z hz
    obtain ⟨_,same,hit⟩ := Finset.mem_filter.mp hz
    have pair := witness z hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,pair.1,pair.2.1⟩
  · exact no_hits round v _ (fun w h => ex ⟨w,h⟩)

/-- Charge any whole batch chosen as a function of the pre-batch prefix.
The charge sums the actual lengths under the full law of worlds, including
worlds where a previous simulated answer already disagreed. -/
theorem prefix_batch {a k R m : ℕ} (round : ℕ)
    (batch : ((j : Index a k) → Option (alphabet R m j)) → List (Slot a k m R)) :
    (Finset.univ.filter (fun w : World a k R m =>
      ∃ q ∈ batch (key (known round) w), hiddenHit round q w)).card * (R*m) ≤
      ∑ w : World a k R m, (batch (key (known round) w)).length := by
  classical
  apply AssembleFiber.batch_charge
  intro z q
  by_cases hz : ∃ v : World a k R m, key (known round) v = z
  · obtain ⟨v,rfl⟩ := hz
    simpa only [Finset.filter_filter,key_eq] using one_address round v q
  · have no (w : World a k R m) : key (known round) w ≠ z := fun e => hz ⟨w,e⟩
    simp [no]

end
end Endpoint14.PrefixCount
