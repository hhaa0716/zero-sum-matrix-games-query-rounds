import M5Init

namespace Review.Scan
open Batch2 Thin Real Finset BinaryReduction.FrontTwoBatch Engine
open scoped Classical
noncomputable section
variable {n J m K N T t : ℕ} {s e q W H : ℝ}

variable [NeZero n]

def Ready (P : Policy n J K) (T N m : ℕ) (W H : ℝ) (D init : Team n)
    (a : Grid n J) (o : Team n × ℕ × Page n K) :=
  init ⊆ o.1 ∧ o.1.card ≤ init.card+(m+2) ∧ stop P T N W H D o.1 a o.2 ∧
    ((tagged D o.2.2).card:ℝ) ≤ H+n/W^2

theorem seeded (P : Policy n J K) (N : ℕ) (D init : Team n) (hn : 2≤n) (hw : 1<W)
    (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (hj : 0<J) (hk : 0<K)
    (op : Staged n T K) (seed : Seeding n T K m H e) :
    Can (T*rounds P) (T*per P T N W D) (e+reserve n K T W)
      (Ready P T N m W H D init) := by
  rw [← zero_add (T*rounds P),← zero_add ((T:ℝ)*per P T N W D)]
  apply (seed J).bind
  intro u
  by_cases h : ∀ b,(b,(0:Fin n)) ∈ u
  · let U := init ∪ u
    have g := fixed P N D U hn hw hh hu hp hj hk op (fun b => mem_union_right _ (h b))
    apply g.map (fun x => (U,x))
    intro a x y z
    have done := y (fun j hj f b => z.2.2 j hj f fun i hi => b i (mem_union_right _ hi))
    exact ⟨subset_union_left,(card_union_le ..).trans (Nat.add_le_add_left z.2.1 _),done,
      (done.2.2.hist.protect done.1 hw hh hu hp done.2.2.low).1⟩
  · have := P.nn
    apply Can.trivial (u,0,fresh u K) (by unfold per stageCost; positivity) (remaining n K T hw)
    exact fun _ z => (h z.1).elim

theorem alone (N : ℕ) (D : Team n) (hn : 2≤n) (hw : 1<W)
    (hh : 0<H) (hu : H≤W^8) (hp : 0<T) (hj : 0<J) (hk : 0<K)
    (op : Staged n T K) (seed : Seeding n T K m H e)
    (room : (m+2:ℝ)+(H+n/W^2) ≤ N) :
    Can (T*rounds (none n J K)) (T*per (none n J K) T N W D) (e+reserve n K T W)
      (fun (a : Grid n J) (x : Page n K) =>
        (∀ j<T,center (board a) (x.F j) = x.Z j) ∧
        ∀ i ∈ D,tally (board a) x.F i 0 T ≤ 6) := by
  apply (seeded (none n J K) N D ∅ hn hw hh hu hp hj hk op seed).map (fun x => x.2.2)
  rintro a ⟨u,t,x⟩ ⟨_,small,done,cost⟩
  change stop _ _ _ _ _ _ u a (t,x) at done
  have bound : x.I.S.card ≤ N := by
    have c := (card_le_card done.2.2.path.alone).trans (card_union_le ..)
    have z : u.card ≤ m+2 := by simpa using small
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ room
    apply (Nat.cast_le.mpr c).trans
    rw [Nat.cast_add]
    exact add_le_add (by exact_mod_cast z) cost
  have eq : t=T := done.2.1.resolve_right (not_lt.mpr bound)
  subst t
  exact ⟨done.2.2.hist.seen.pay,fun i hi => (done.2.2.hist.past i hi _ le_rfl).le⟩

theorem full (hn : 2≤n) (hw : 1<W) (hp : 0<T) (hj : 0<J) (hk : 0<K)
    (op : Staged n T K) :
    Can (T*rounds (none n J K)) (T*per (none n J K) T (2*n) W ∅) (reserve n K T W)
      (fun (a : Grid n J) (x : Page n K) =>
        (∀ j<T,center (board a) (x.F j) = x.Z j) ∧
        ∀ i ∈ (univ : Team n),tally (board a) x.F i 0 T ≤ 6) := by
  apply (fixed (none n J K) (2*n) ∅ univ hn hw (H:=1) (by norm_num)
    (one_le_pow₀ hw.le) hp hj hk op (fun _ => mem_univ _)).map Prod.snd
  rintro a ⟨t,x⟩ h
  have cv : Cover T K 1 (board a) univ := by
    intro t _ f good
    have e : hot t (board a) f = ∅ := eq_empty_of_forall_notMem (by
      intro i hi
      obtain ⟨r,k,h,l,z⟩ := (mem_filter.mp hi).2
      linarith [good i (mem_univ _) r k h l])
    rw [e];simp
  have ok := h cv
  have lt : x.I.S.card ≤ 2*n := by simpa [Label] using card_le_univ x.I.S
  have eq : t=T := ok.2.1.resolve_right (not_lt.mpr lt)
  subst t
  exact ⟨ok.2.2.hist.seen.pay,fun i hi =>
    (ok.2.2.hist.seen.interval i hi 0 T (Nat.zero_le _) le_rfl).trans (by norm_num)⟩

#print axioms seeded
#print axioms alone
#print axioms full
end
end Review.Scan
