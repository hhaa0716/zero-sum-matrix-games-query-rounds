import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Group.Nat

/-! The conditioning key at the start of batch m. The first exposed rows
are recorded individually. On the column side the analyst is allowed the
entire permutation outside the current layer, including the order of all
labels that already left. The terminal column remains unexposed. -/
namespace Paper01.NearSimulation

abbrev World (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev Cell (n : ℕ) := Fin n × Fin n

def prefixKey {n : ℕ} (sizes : ℕ → ℕ) (m : ℕ) (w : World n) :
    (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) :=
  (fun k => if k.val < (m+1)/2 then some (w.1 k) else none,
   fun k => if sizes (m/2) ≤ k.val then some (w.2 k) else none)

theorem prefixKey_eq {n : ℕ} (sizes : ℕ → ℕ) (m : ℕ) (w w' : World n) :
    prefixKey sizes m w = prefixKey sizes m w' ↔
      (∀ k : Fin n, k.val < (m+1)/2 → w.1 k = w'.1 k) ∧
      (∀ k : Fin n, sizes (m/2) ≤ k.val → w.2 k = w'.2 k) := by
  constructor
  · intro eq
    constructor
    · intro k hk
      simpa [prefixKey,hk] using congrFun (congrArg Prod.fst eq) k
    · intro k hk
      simpa [prefixKey,hk] using congrFun (congrArg Prod.snd eq) k
  · rintro ⟨row,col⟩
    apply Prod.ext
    · funext k
      by_cases h : k.val < (m+1)/2
      · simp [prefixKey,h,row k h]
      · simp [prefixKey,h]
    · funext k
      by_cases h : sizes (m/2) ≤ k.val
      · simp [prefixKey,h,col k h]
      · simp [prefixKey,h]

/-- A physical label whose inverse rank has been revealed has that same
inverse rank in every completion of the conditioning key. -/
theorem inverse_eq {n : ℕ} (p p' : Equiv.Perm (Fin n)) (S : Fin n → Prop)
    (agree : ∀ k, S k → p k = p' k) (i : Fin n) (known : S (p.symm i)) :
    p.symm i = p'.symm i := by
  apply p'.injective
  calc
    p' (p.symm i) = p (p.symm i) := (agree _ known).symm
    _ = p' (p'.symm i) := by simp

/-- An observed complement fixes membership in every layer whose rank
cutoff is at or above the current cutoff. -/
theorem inverse_lt_iff {n : ℕ} (p p' : Equiv.Perm (Fin n)) {cap b : ℕ}
    (agree : ∀ k : Fin n, cap ≤ k.val → p k = p' k) (j : Fin n) (hb : cap ≤ b) :
    (p.symm j).val < b ↔ (p'.symm j).val < b := by
  constructor
  · intro h
    by_contra! h'
    have eq := inverse_eq p' p (fun k => cap ≤ k.val) (fun k hk => (agree k hk).symm)
      j (hb.trans h')
    rw [eq] at h'
    omega
  · intro h
    by_contra! h'
    have eq := inverse_eq p p' (fun k => cap ≤ k.val) agree j (hb.trans h')
    rw [eq] at h'
    omega

#print axioms prefixKey_eq
end Paper01.NearSimulation
