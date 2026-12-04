import AdaptiveTranscript

/-! Compile two simultaneous entry-query batches into a deterministic
history-only rule. Unqueried coordinates of each observed batch are filled
with a fixed entry, so the second query and the output see only past replies. -/
namespace Paper01.Upper.DegreeTwoExecutor

open Paper01.Adaptive

variable {Cell Entry Result : Type} [Inhabited Entry]

/-- Extend a recorded batch by assigning the default value to unqueried cells. -/
noncomputable def decode (batch : List (Cell × Entry)) (p : Cell) : Entry := by
  classical
  exact if h : ∃ v, (p,v) ∈ batch then h.choose else default

theorem decode_observed (A : Cell → Entry) (Q : Finset Cell) (p : Cell)
    (hp : p ∈ Q) : A p = decode (Q.toList.map (fun u => (u,A u))) p := by
  classical
  have h : ∃ v, (p,v) ∈ Q.toList.map (fun u => (u,A u)) :=
    ⟨A p,List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩⟩
  simp only [decode, dif_pos h]
  obtain ⟨u,_,heq⟩ := List.mem_map.mp h.choose_spec
  obtain ⟨rfl,hv⟩ := Prod.mk.inj heq
  exact hv

/-- The bound holds on every board. The output guarantee only requires
the promise on the board for which correctness is claimed. -/
theorem compile (ok : (Cell → Entry) → Prop) (correct : (Cell → Entry) → Result → Prop)
    (K : ℕ) (spec : ∃ Q₁ : Finset Cell, ∀ B₁ : Cell → Entry, ∃ Q₂ : Finset Cell,
      Q₁.card + Q₂.card ≤ K ∧
      ∀ B₂ : Cell → Entry, ∃ z : Result, ∀ A : Cell → Entry, ok A →
        (∀ p ∈ Q₁, A p = B₁ p) → (∀ p ∈ Q₂, A p = B₂ p) → correct A z) :
    ∃ (ask : Rule Cell Entry) (read : Transcript Cell Entry → Result), ∀ A,
      queryCount (run ask (fun _ => A) 2) ≤ K ∧
      (ok A → correct A (read (run ask (fun _ => A) 2))) := by
  classical
  obtain ⟨Q₁,hQ⟩ := spec
  choose Q₂ cost hOut using hQ
  choose out valid using hOut
  let ask : Rule Cell Entry := fun t h =>
    if t = 0 then Q₁.toList else (Q₂ (decode (h.headD []))).toList
  let read : Transcript Cell Entry → Result := fun h =>
    out (decode (h.tail.headD [])) (decode (h.headD []))
  refine ⟨ask,read,?_⟩
  intro A
  let first := Q₁.toList.map (fun p => (p,A p))
  let second := (Q₂ (decode first)).toList.map (fun p => (p,A p))
  have history : run ask (fun _ => A) 2 = [second,first] := by simp [run,ask,first,second]
  rw [history]
  constructor
  · simpa [queryCount,first,second,Nat.add_comm] using cost (decode first)
  · intro hA
    exact valid (decode first) (decode second) A hA
      (decode_observed A Q₁) (decode_observed A (Q₂ (decode first)))

#print axioms compile

end Paper01.Upper.DegreeTwoExecutor
