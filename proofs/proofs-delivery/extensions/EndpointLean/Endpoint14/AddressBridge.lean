import Endpoint14.TreeDual

/-! The bucket and public word in an actual three-entry dictionary query
determine *one* letter coordinate, even though an intermediate time row can
be both the end of one segment and the start of another. Indices in a bucket
are zero based: bucket `t` contains the secret location of time `t+1`. -/

namespace Endpoint14.AddressBridge

open TreeWeights TreeDual WordFamily

abbrev Address (a T R : ℕ) :=
  Node a ⊕ (Fin (2^a) ⊕ (Fin T × Fin R))

/-- Public nodes and markers stay fixed; each secret time has its own bucket. -/
def placement {a T R : ℕ} (slot : Fin T → Fin R) : Row a T ↪ Address a T R where
  toFun := Sum.map id (Sum.map id (fun t => (t,slot t)))
  inj' := by
    let forget : Address a T R → Row a T := Sum.map id (Sum.map id Prod.fst)
    have retract (r : Row a T) :
        forget (Sum.map id (Sum.map id (fun t => (t,slot t))) r) = r := by
      rcases r with n | (p | t) <;> rfl
    intro r s h
    simpa only [retract] using congrArg forget h

theorem at_bucket {a T R : ℕ} {J : Type} (slot : Fin T → Fin R)
    (A : Row a T → J → ℚ) (t : Fin T) (u : Fin R) (c : J) :
    placeRows (placement slot) A (.inr (.inr (t,u))) c =
      if slot t = u then A (.inr (.inr t)) c else 0 := by
  classical
  by_cases e : slot t = u
  · subst u
    rw [if_pos rfl]
    exact placeRows_at (placement slot) A (.inr (.inr t)) c
  · rw [if_neg e]
    have none (r : Row a T) : placement slot r ≠ .inr (.inr (t,u)) := by
      rcases r with n | (p | j)
      · change (Sum.inl n : Address a T R) ≠ .inr (.inr (t,u))
        simp
      · change (Sum.inr (Sum.inl p) : Address a T R) ≠ .inr (.inr (t,u))
        simp
      · change Sum.inr (Sum.inr (j,slot j)) ≠ _
        intro h
        have he := Sum.inr.inj (Sum.inr.inj h)
        have hj : j = t := congrArg Prod.fst he
        subst j
        exact e (congrArg Prod.snd he)
    simp [placeRows, none]

/-- The matching candidate agrees with the secret strictly before its
prefix length, including when the entire word matches. -/
theorem letter_before_length {L m : ℕ} (s w : Word L m) (d : Fin L)
    (h : d.val < (narrowLabel s (w,0)).val) : w d = s d := by
  by_cases e : w = s
  · rw [e]
  · exact (firstMismatch_spec s w e).2 d (by simpa [narrowLabel,e] using h)

private theorem letter_at_length {L m : ℕ} (s w : Word L m) (d : Fin L)
    (h : d.val = (narrowLabel s (w,0)).val) : w d ≠ s d := by
  by_cases hw : w = s
  · have he : d.val = L := by simpa [narrowLabel,hw] using h
    have := d.isLt
    omega
  · have he : d = firstMismatch s w hw := Fin.ext (by simpa [narrowLabel,hw] using h)
    rw [he]
    exact (firstMismatch_spec s w hw).1

/-- Deciding that the prefix length is exactly j needs its next letter
when j is internal. When j=L, all L letters already suffice. -/
theorem length_eq_of_agree {L m : ℕ} {s s' w : Word L m} {j : Fin (L+1)}
    (agree : ∀ d : Fin L, d.val ≤ j.val → s d = s' d)
    (he : narrowLabel s (w,0) = j) : narrowLabel s' (w,0) = j := by
  apply Fin.ext
  have hj := congrArg Fin.val he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · let d : Fin L := ⟨(narrowLabel s' (w,0)).val, by have := j.isLt; omega⟩
    have hb := letter_before_length s w d (by change (narrowLabel s' (w,0)).val < _; omega)
    exact letter_at_length s' w d rfl (hb.trans (agree d (Nat.le_of_lt hlt)))
  · let d : Fin L := ⟨j.val, by have := (narrowLabel s' (w,0)).isLt; omega⟩
    have hb := letter_before_length s' w d hgt
    exact letter_at_length s w d hj.symm (hb.trans (agree d le_rfl).symm)

theorem length_eq_iff_of_agree {L m : ℕ} {s s' w : Word L m} {j : Fin (L+1)}
    (agree : ∀ d : Fin L, d.val ≤ j.val → s d = s' d) :
    narrowLabel s (w,0) = j ↔ narrowLabel s' (w,0) = j :=
  ⟨length_eq_of_agree agree, length_eq_of_agree (fun d h => (agree d h).symm)⟩

/-- A word-column entry away from the public rows can only be a segment
start with a positive match or the end of its exact positive prefix. -/
theorem strong_sites {a k : ℕ} (p : Fin (2^a)) (j : Fin (k+2))
    (t : Fin (2^a*(k+1)))
    (nz : strongBoard (.inr (.inr t)) (.inr (.inr (p,j))) ≠ 0) :
    0 < j.val ∧ (t.val+1 = p.val*(k+1) ∨ t.val+1 = p.val*(k+1)+j.val) := by
  have hj : j.val ≠ 0 := by
    intro hz
    apply nz
    simp [strongBoard,coreColumn,prefixColumn,hz,entries,atom]
  refine ⟨Nat.pos_of_ne_zero hj, ?_⟩
  by_contra! h
  have distinct (z : Fin (k+2)) (hz : t.val+1 ≠ p.val*(k+1)+z.val) :
      (.inr (.inr t) : CoreRows a k) ≠ timeRow (segmentTime p z) := by
    intro e
    have et : timeRow (a:=a) t.succ = timeRow (segmentTime p z) := by
      simpa [timeRow] using e
    exact hz (congrArg Fin.val (timeRow_injective et))
  apply nz
  have hstart := distinct 0 (by simpa using h.1)
  have hstop := distinct j h.2
  simp [strongBoard,coreColumn,prefixColumn,hj,entries,atom,hstart,hstop]

def boardFor {a k : ℕ} (strong : Bool) : CoreRows a k → CoreCols a k → ℚ :=
  if strong then strongBoard else weakBoard

theorem nonzero_strong_of_either {a k : ℕ} (b : Bool) (r : CoreRows a k)
    (c : CoreCols a k) (nz : boardFor b r c ≠ 0) : strongBoard r c ≠ 0 := by
  cases b with
  | true => exact nz
  | false =>
    change weakBoard r c ≠ 0 at nz
    by_cases h : r = timeRow (Fin.last (2^a*(k+1)))
    · subst r
      exact False.elim (nz (weak_last_zero c))
    · simpa [weakBoard,atom,h] using nz

/-- For a start row test the first letter. For an arriving prefix test its
last matched letter. Clamping defines the coordinate also on impossible
bucket/segment pairs. Its value is fixed before the batch is answered. -/
def testedLetter {a k : ℕ} (p : Fin (2^a)) (t : Fin (2^a*(k+1))) : Fin (k+1) :=
  ⟨min (t.val - p.val*(k+1)) k, by omega⟩

/-- A nonbackground entry of either placed dictionary board at a word
column requires a simultaneous hit on the specified row slot and on one
publicly determined letter. The latter global index is at least the bucket
index, hence is fresh for a batch chosen before this time. -/
theorem simultaneous_hit {a k m R : ℕ} (b : Bool)
    (slot : Fin (2^a*(k+1)) → Fin R) (secret : Fin (2^a) → Word (k+1) m)
    (p : Fin (2^a)) (w : Word (k+1) m) (t : Fin (2^a*(k+1))) (u : Fin R)
    (nz : placeRows (placement slot)
      (fun r c => boardFor b r (compressColumns secret c))
      (.inr (.inr (t,u))) (.inr (.inr (p,w))) ≠ 0) :
    slot t = u ∧ w (testedLetter p t) = secret p (testedLetter p t) ∧
      t.val ≤ p.val*(k+1) + (testedLetter p t).val := by
  rw [at_bucket] at nz
  split at nz
  next hit =>
    let j := narrowLabel (secret p) (w,0)
    have hn := nonzero_strong_of_either b _ _ nz
    change strongBoard (.inr (.inr t)) (.inr (.inr (p,j))) ≠ 0 at hn
    obtain ⟨hj, hs | he⟩ := strong_sites p j t hn
    · have ht : (testedLetter p t).val = 0 := by
        change min _ _ = 0
        omega
      refine ⟨hit,letter_before_length (secret p) w _ ?_,?_⟩
      · change _ < j.val
        omega
      · omega
    · have hbound := j.isLt
      have ht : (testedLetter p t).val + 1 = j.val := by
        change min _ _ + 1 = _
        omega
      refine ⟨hit,letter_before_length (secret p) w _ ?_,?_⟩
      · change _ < j.val
        omega
      · omega
  next _ => exact False.elim (nz rfl)

/-- At an arbitrary actual column, a nonzero hidden-bucket answer first
identifies this column as a word column. Calibration columns never produce
an exception in the delayed simulator. -/
theorem dictionary_hit {a k m R : ℕ} (b : Bool)
    (slot : Fin (2^a*(k+1)) → Fin R) (secret : Fin (2^a) → Word (k+1) m)
    (t : Fin (2^a*(k+1))) (u : Fin R) (c : ColumnsFor a (Word (k+1) m))
    (nz : placeRows (placement slot) (fun r q => boardFor b r (compressColumns secret q))
      (.inr (.inr (t,u))) c ≠ 0) :
    ∃ p w, c = .inr (.inr (p,w)) ∧ slot t = u ∧
      w (testedLetter p t) = secret p (testedLetter p t) ∧
      t.val ≤ p.val*(k+1) + (testedLetter p t).val := by
  rcases c with ⟨d,i⟩ | (p | ⟨p,w⟩)
  · rw [at_bucket] at nz
    split at nz
    · have h := nonzero_strong_of_either b _ _ nz
      simp [strongBoard,compressColumns,coreColumn,entries,atom] at h
    · contradiction
  · rw [at_bucket] at nz
    split at nz
    · have h := nonzero_strong_of_either b _ _ nz
      simp [strongBoard,compressColumns,coreColumn,entries,atom] at h
    · contradiction
  · exact ⟨p,w,rfl,simultaneous_hit b slot secret p w t u nz⟩

private theorem atom_at_time {a T : ℕ} (t : Fin T) (z : Fin (T+1)) :
    atom (timeRow (a:=a) z) (.inr (.inr t)) = if t.val+1 = z.val then 1 else 0 := by
  have eqrows : (.inr (.inr t) : Row a T) = timeRow z ↔ t.val+1 = z.val := by
    change timeRow (a:=a) t.succ = timeRow z ↔ _
    exact timeRow_injective.eq_iff.trans Fin.ext_iff
  simp [atom,eqrows]

private theorem word_at_time {a k : ℕ} (t : Fin (2^a*(k+1))) (p : Fin (2^a))
    (j : Fin (k+2)) :
    strongBoard (.inr (.inr t)) (.inr (.inr (p,j))) =
      if j.val = 0 then 0 else
        (if t.val+1 = p.val*(k+1)+j.val then 1 else 0) -
        (if t.val+1 = p.val*(k+1) then 1 else 0) := by
  by_cases h : j.val = 0
  · simp [strongBoard,coreColumn,prefixColumn,h,entries,atom]
  · simp only [strongBoard,coreColumn,prefixColumn,h,if_false,entries,atom_at_time,
      segmentTime,Fin.val_zero,Nat.add_zero]
    have hz : atom (.inr (.inl p)) (.inr (.inr t) : CoreRows a k) = 0 := by simp [atom]
    rw [hz]
    ring

/-- Immediately after revealing the letter at time H_{t+1}, its row can
be answered without looking at any later segment or letter. -/
theorem revealed_strong_agrees {a k m : ℕ} (t : Fin (2^a*(k+1))) (p : Fin (2^a))
    (w s s' : Word (k+1) m)
    (agree : ∀ d, p.val*(k+1)+d.val ≤ t.val+1 → s d = s' d) :
    strongBoard (.inr (.inr t)) (.inr (.inr (p,narrowLabel s (w,0)))) =
    strongBoard (.inr (.inr t)) (.inr (.inr (p,narrowLabel s' (w,0)))) := by
  rw [word_at_time,word_at_time]
  by_cases hstart : p.val*(k+1) ≤ t.val+1
  · have hz := length_eq_iff_of_agree (w:=w) (j:=(0 : Fin (k+2)))
      (fun d hd => agree d (by have : d.val = 0 := Nat.le_zero.mp hd; omega))
    simp only [Fin.ext_iff,Fin.val_zero] at hz
    have endpoint (v v' : Word (k+1) m)
        (same : ∀ d, p.val*(k+1)+d.val ≤ t.val+1 → v d = v' d)
        (e : t.val+1 = p.val*(k+1)+(narrowLabel v (w,0)).val) :
        t.val+1 = p.val*(k+1)+(narrowLabel v' (w,0)).val := by
      have he := length_eq_of_agree (w:=w) (j:=narrowLabel v (w,0))
        (fun d hd => same d (by omega)) rfl
      rwa [he]
    have hep := Iff.intro (endpoint s s' agree) (endpoint s' s (fun d hd => (agree d hd).symm))
    simp only [hz,hep]
  · have ns : t.val+1 ≠ p.val*(k+1) := by omega
    have ne (v : Word (k+1) m) : t.val+1 ≠ p.val*(k+1)+(narrowLabel v (w,0)).val := by omega
    simp [ns,ne]

/-- The weak deletion changes only the unrevealed terminal time. This
and revealed_strong_agrees apply to the same concrete bucket entry used
by simultaneous_hit above. -/
theorem before_terminal_agrees {a k : ℕ} (b : Bool) (t : Fin (2^a*(k+1)))
    (ht : t.val+1 < 2^a*(k+1)) (c : CoreCols a k) :
    boardFor b (.inr (.inr t)) c = strongBoard (.inr (.inr t)) c := by
  cases b with
  | true => rfl
  | false =>
    simp [boardFor,weakBoard,atom_at_time,Nat.ne_of_lt ht]

/-- On a revealed nonterminal bucket, every actual column (including both
calibration types) has a unique answer under every completion of the
revealed letters and row slots and under either choice of the hidden bit. -/
theorem revealed_bucket_agrees {a k m R : ℕ} (b b' : Bool)
    (slot slot' : Fin (2^a*(k+1)) → Fin R)
    (s s' : Fin (2^a) → Word (k+1) m) (t : Fin (2^a*(k+1))) (u : Fin R)
    (c : ColumnsFor a (Word (k+1) m)) (ht : t.val+1 < 2^a*(k+1))
    (rowSeen : slot t = slot' t)
    (seen : ∀ p (d : Fin (k+1)), p.val*(k+1)+d.val ≤ t.val+1 → s p d = s' p d) :
    placeRows (placement slot) (fun r q => boardFor b r (compressColumns s q))
        (.inr (.inr (t,u))) c =
    placeRows (placement slot') (fun r q => boardFor b' r (compressColumns s' q))
        (.inr (.inr (t,u))) c := by
  rw [at_bucket, at_bucket, rowSeen]
  by_cases hit : slot' t = u
  · simp only [hit,if_true,before_terminal_agrees _ t ht]
    rcases c with q | (p | ⟨p,w⟩)
    · rfl
    · rfl
    · exact revealed_strong_agrees t p w (s p) (s' p) (seen p)
  · simp [hit]

end Endpoint14.AddressBridge
