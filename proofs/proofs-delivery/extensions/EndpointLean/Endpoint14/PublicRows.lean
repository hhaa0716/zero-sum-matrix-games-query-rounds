import Endpoint14.AddressBridge

namespace Endpoint14.AddressBridge

open TreeWeights TreeDual WordFamily

abbrev PublicRow (a : ℕ) := Node a ⊕ Fin (2^a)

def publicCore {a T : ℕ} : PublicRow a → Row a T
  | .inl n => .inl n
  | .inr p => .inr (.inl p)

def publicAddress {a T R : ℕ} : PublicRow a → Address a T R
  | .inl n => .inl n
  | .inr p => .inr (.inl p)

private theorem at_public {a T R : ℕ} {J : Type} (slot : Fin T → Fin R)
    (A : Row a T → J → ℚ) (u : PublicRow a) (c : J) :
    placeRows (placement slot) A (publicAddress u) c = A (publicCore u) c := by
  have placed : placement slot (publicCore u) = publicAddress u := by cases u <;> rfl
  rw [← placed, placeRows_at]

private theorem time_atom_public {a T : ℕ} (u : PublicRow a) (t : Fin (T+1)) :
    atom (timeRow t) (publicCore u) =
      if t.val = 0 then atom (.inl (root a)) (publicCore (T:=T) u) else 0 := by
  refine Fin.cases ?_ (fun j => ?_) t
  · simp [timeRow]
  · cases u <;> simp [timeRow,publicCore,atom]

/-- Deleting the terminal entry affects no public row, even after an
arbitrary hidden placement. -/
theorem public_boardFor {a k : ℕ} (b : Bool) (u : PublicRow a)
    (c : CoreCols a k) :
    boardFor b (publicCore u) c = strongBoard (publicCore u) c := by
  cases b with
  | true => rfl
  | false =>
    have hT : 2^a*(k+1) ≠ 0 := by positivity
    simp [boardFor,weakBoard,time_atom_public,hT]

private theorem public_word {a k : ℕ} (u : PublicRow a) (p : Fin (2^a)) (j : Fin (k+2)) :
    strongBoard (publicCore u) (.inr (.inr (p,j))) =
      atom (.inr (.inl p)) (publicCore (T:=2^a*(k+1)) u) -
        (if p.val = 0 ∧ j.val ≠ 0 then
          atom (.inl (root a)) (publicCore (T:=2^a*(k+1)) u) else 0) := by
  by_cases hj : j.val = 0
  · simp [strongBoard,coreColumn,prefixColumn,hj,entries]
  · have stop : (segmentTime p j).val ≠ 0 := by
      change p.val*(k+1)+j.val ≠ 0
      omega
    have start : (segmentTime (L:=k+1) p 0).val = 0 ↔ p.val = 0 := by
      change p.val*(k+1)+0 = 0 ↔ p.val = 0
      simp
    simp [strongBoard,coreColumn,prefixColumn,hj,entries,time_atom_public,stop,start]

/-- D₀ is the only secret letter affecting a public row: the first
segment debits the root if its first letter matches. Public calibration
columns and marker-row values are independent of all hidden placements. -/
theorem public_dictionary_agrees {a k m R : ℕ} (b b' : Bool)
    (slot slot' : Fin (2^a*(k+1)) → Fin R)
    (s s' : Fin (2^a) → Word (k+1) m) (u : PublicRow a)
    (c : ColumnsFor a (Word (k+1) m)) (first : s 0 0 = s' 0 0) :
    placeRows (placement slot) (fun r q => boardFor b r (compressColumns s q))
        (publicAddress u) c =
      placeRows (placement slot') (fun r q => boardFor b' r (compressColumns s' q))
        (publicAddress u) c := by
  rw [at_public,at_public,public_boardFor,public_boardFor]
  rcases c with n | (p | ⟨p,w⟩)
  · rfl
  · rfl
  · change strongBoard (publicCore u) (.inr (.inr (p,narrowLabel (s p) (w,0)))) =
        strongBoard (publicCore u) (.inr (.inr (p,narrowLabel (s' p) (w,0))))
    rw [public_word,public_word]
    by_cases hp : p.val = 0
    · have pz : p = 0 := Fin.ext hp
      have hz := length_eq_iff_of_agree (s:=s p) (s':=s' p) (w:=w) (j:=(0 : Fin (k+2)))
        (fun d hd => by
          have dz : d = 0 := Fin.ext (Nat.le_zero.mp hd)
          simpa only [pz,dz] using first)
      simp only [Fin.ext_iff,Fin.val_zero] at hz
      by_cases h0 : (narrowLabel (s p) (w,0)).val = 0
      · simp [hp,h0,hz.mp h0]
      · simp [hp,h0,mt hz.mpr h0]
    · simp [hp]

end Endpoint14.AddressBridge
