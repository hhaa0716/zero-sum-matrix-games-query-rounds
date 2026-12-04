import TightPrefixSearch

/-! Any batch of publicly indexed lines can be implemented as simultaneous
queries to their public coordinate lists. The decoder reconstructs each
line solely from the raw batch. Duplicate entries are charged each time. -/
namespace Paper01.TightLineRule
open Adaptive
noncomputable section
open scoped Classical

variable {J W X V : Type*} [Fintype J] [Inhabited V]

def expand (addr : W → J → X) (ws : List W) : List X :=
  ws.flatMap (fun w => (Finset.univ : Finset J).toList.map (addr w))

theorem expand_length (addr : W → J → X) (ws : List W) :
    (expand addr ws).length = Fintype.card J * ws.length := by
  induction ws with
  | nil => simp [expand]
  | cons w tail ih =>
    simp [expand] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

def lookup (batch : List (X × V)) (x : X) : V :=
  if h : ∃ v, (x,v) ∈ batch then h.choose else default

private theorem lookup_true (src : List X) (oracle : X → V) {x : X} (hx : x ∈ src) :
    lookup (src.map (fun i => (i,oracle i))) x = oracle x := by
  have h : ∃ v, (x,v) ∈ src.map (fun i => (i,oracle i)) :=
    ⟨oracle x,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  rw [lookup,dif_pos h]
  obtain ⟨w,_,hw⟩ := List.mem_map.mp h.choose_spec
  simpa using (Prod.mk.inj hw).2.symm.trans (congrArg oracle (Prod.mk.inj hw).1)

def unpack (addr : W → J → X) (ask : Rule W (J → V)) :
    Transcript X V → Transcript W (J → V)
  | [] => []
  | b :: tail =>
    let old := unpack addr ask tail
    ((ask tail.length old).map (fun w => (w, fun j => lookup b (addr w j)))) :: old

def rule (addr : W → J → X) (ask : Rule W (J → V)) : Rule X V :=
  fun t tr => expand addr (ask t (unpack addr ask tr))

theorem trace (addr : W → J → X) (ask : Rule W (J → V))
    (oracle : ℕ → X → V) (t : ℕ) :
    unpack addr ask (run (rule addr ask) oracle t) =
      run ask (fun t w j => oracle t (addr w j)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run,unpack,run_length,ih,List.cons.injEq,and_true]
    apply List.map_congr_left
    intro w hw
    congr 1
    funext j
    apply lookup_true
    change addr w j ∈ expand addr _
    unfold expand
    refine List.mem_flatMap.mpr ⟨w,?_,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    simpa only [ih] using hw

theorem count (addr : W → J → X) (ask : Rule W (J → V))
    (oracle : ℕ → X → V) (t : ℕ) :
    queryCount (run (rule addr ask) oracle t) =
      Fintype.card J * queryCount (run ask (fun t w j => oracle t (addr w j)) t) := by
  induction t with
  | zero => simp [run,queryCount]
  | succ t ih =>
    rw [queryCount_succ,queryCount_succ,ih,Nat.mul_add]
    have lens (hist : Transcript X V) : (rule addr ask t hist).length = Fintype.card J * (ask t (unpack addr ask hist)).length := expand_length _ _
    rw [lens,trace]

#print axioms trace
#print axioms count
end
end Paper01.TightLineRule
