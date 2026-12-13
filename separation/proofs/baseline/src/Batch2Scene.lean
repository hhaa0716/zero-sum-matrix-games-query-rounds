import Batch2Packet

namespace Batch2.Lot
open Finset
open scoped Classical
noncomputable section
variable {I H : Type} [Fintype I] [Fintype H] {v : H → I → ℝ}

abbrev Packet (H I : Type) := (I × I) × (H → Mark I)
abbrev Scene (H I : Type) := H → Packet H I

def pack (v : H → I → ℝ) (a : H) :=
  joint (drafts (v a)) (fun x => family (fun b => correction (v a) (v b) x))

def scene (v : H → I → ℝ) := family (pack v)

def play (d : Scene H I) (a b : H) := (d a).2 b

theorem pack_prob (hv : ∀ a, Prob (v a)) (a : H) : Prob (pack v a) :=
  joint_prob (drafts_prob (hv a)) (fun x => family_prob
    (fun b => correction_prob (hv a) (hv b) x))

theorem scene_prob (hv : ∀ a, Prob (v a)) : Prob (scene v) := family_prob (pack_prob hv)

theorem scene_law (hv : ∀ a, Prob (v a)) (a b : H) (f : Mark I → ℝ) :
    E (scene v) (fun d => f (play d a b)) =
    E (fun o : Mark I => flag (v a) (v b) o.1 o.2) f := by
  unfold play
  rw [scene,coordinate (pack_prob hv) a (fun x => f (x.2 b)),pack,split]
  apply Eq.trans _ (correction_law (hv a) (hv b) f)
  apply congrArg (E (drafts (v a)))
  funext x
  exact coordinate (fun c => correction_prob (hv a) (hv c) x) b f

theorem covered (hv : ∀ a, Prob (v a)) {d : Scene H I}
    (hd : 0 < scene v d) (a b : H) (h : (play d a b).2 = false) :
    (play d a b).1 = (d a).1.1 ∨ (play d a b).1 = (d a).1.2 := by
  have e := pos_coord (fun a => (pack_prob hv a).1) hd a
  have ep := pos_of_mul_pos_right e ((drafts_prob (hv a)).1 _)
  exact ordinary_mem
    (pos_coord (fun c => (correction_prob (hv a) (hv c) (d a).1).1) ep b) h

def flagged (p z : I → ℝ) (o : Mark I) := flag p z o.1 o.2
def shown (o : Mark I) : ℝ := if o.2 then 0 else 1

theorem label_law {p z : I → ℝ} (hp : Prob p) (hz : Prob z) (f : I → ℝ) :
    E (flagged p z) (fun o => f o.1) = E z f := by
  simp [E,Fintype.sum_prod_type,flagged,flag]
  exact sum_congr rfl fun i _ => by rw [add_comm,← add_mul,(flags hp hz i).2.2]

theorem flag_law (p z : I → ℝ) :
    E (flagged p z) (fun o => 1 - shown o) = rate p z := by
  simp [E,Fintype.sum_prod_type,flagged,flag,shown,rate]

#print axioms scene_law
#print axioms covered
#print axioms label_law
end
end Batch2.Lot

