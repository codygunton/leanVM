module

public import LeanVM.Guest.Pops
public import LeanVM.Guest.Memory.Alloc
import ProverAsm.Heavy

/-!
# How much an evaluation of the guest pops

`popSize`: one for the entry, its words, and the bytes of its stream's name. `fnPops ss`: the most that a path through the statements `ss` pops itself, by the text alone (a branch counts with its greater arm).

**`pops_le`**: if each function's `fnPops` is at most `c` times its frame size, a call tree pops at most `c` times the words that it allocates. No fact about the memory is used, and not that the tree is valid.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- The size of an entry with its stream's name. -/
def popSize (p : Pop) : Nat := 1 + p.2.length + p.1.utf8ByteSize

/-- The size of a list of entries. -/
def popsSize (ps : List Pop) : Nat := (ps.map popSize).sum

/-- The words of a destination. -/
def destLen : Dest → Nat
  | .stack cells => cells.length
  | .heap _ _ len => len

/-- What an atom pops at most. -/
def atomPops : Atom → Nat
  | .hint (.witness s d) => 1 + destLen d + s.utf8ByteSize
  | _ => 0

mutual
/-- What a statement's path pops itself at most. -/
def stmtPops : Stmt → Nat
  | .atom a => atomPops a
  | .ite _ z n => max (fnPops z) (fnPops n)
  | .match_ _ arms => armsPops arms
  | _ => 0

/-- **What a path through a block pops itself at most.** -/
def fnPops : List Stmt → Nat
  | [] => 0
  | s :: ss => stmtPops s + fnPops ss

/-- The greatest of the arms. -/
def armsPops : List (List Stmt) → Nat
  | [] => 0
  | a :: as => max (fnPops a) (armsPops as)
end

/-- The events of an outcome. -/
def outEvents : Out → List Ev
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

end

theorem popsSize_append (a b : List Pop) : popsSize (a ++ b) = popsSize a + popsSize b := by
  rw [popsSize, List.map_append, List.sum_append, popsSize, popsSize]

theorem popsSize_nil : popsSize [] = 0 := rfl

variable {rd : Reader} {σ : LeanVM.Guest.Core.Val}

theorem atomPops_le (a : Atom) : popsSize (a.pops rd σ) ≤ atomPops a := by
  cases a with
  | hint h =>
    cases h with
    | witness s d => cases d <;> simp [Atom.pops, LeanVM.Guest.Core.Hint.pops, Dest.words, popsSize, popSize, atomPops, destLen]
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem evPops_append (a b : List Ev) : evPops rd σ (a ++ b) = evPops rd σ a ++ evPops rd σ b := List.flatMap_append

theorem outEvents_pre (es : List Ev) (o : Out) : popsSize (evPops rd σ (outEvents (o.pre es))) ≤ popsSize (evPops rd σ es) + popsSize (evPops rd σ (outEvents o)) := by
  cases o with
  | fall _ => rw [Out.pre, outEvents, outEvents, evPops_append, popsSize_append]
  | ret _ _ => rw [Out.pre, outEvents, outEvents, evPops_append, popsSize_append]
  | stuck => exact Nat.zero_le _

theorem outEvents_seq (o k : Out) : popsSize (evPops rd σ (outEvents (o.seq k))) ≤ popsSize (evPops rd σ (outEvents o)) + popsSize (evPops rd σ (outEvents k)) := by
  cases o with
  | fall es => exact outEvents_pre es k
  | ret _ _ => exact Nat.le_add_right _ _
  | stuck => exact Nat.zero_le _

theorem pick_pops (x : V) (args rets : List V) : ∀ (j : Nat) (fs : List FnId), popsSize (evPops rd σ (outEvents (pick σ x args rets j fs))) = 0
  | _, [] => rfl
  | j, f :: fs => by
    rw [pick]
    split
    · rfl
    · exact pick_pops x args rets (j + 1) fs

mutual
theorem walk1_pops : ∀ s : Stmt, popsSize (evPops rd σ (outEvents (walk1 σ s))) ≤ stmtPops s
  | .atom a => by
    have h : evPops rd σ [.atom a] = a.pops rd σ := by simp [evPops, Ev.pops]
    rw [walk1, outEvents, h, stmtPops]
    exact atomPops_le a
  | .ite c z n => by
    rw [walk1, stmtPops]
    refine Nat.le_trans (outEvents_pre _ _) ?_
    have h : popsSize (evPops rd σ [.inK c]) = 0 := rfl
    rw [h, Nat.zero_add]
    split
    · exact Nat.le_trans (walk_pops z) (Nat.le_max_left _ _)
    · exact Nat.le_trans (walk_pops n) (Nat.le_max_right _ _)
  | .match_ x arms => by
    rw [walk1, stmtPops]
    exact arms_pops x 0 arms
  | .call .. => by rw [walk1]; exact Nat.zero_le _
  | .callIf c f args => by
    rw [walk1]
    split <;> exact Nat.zero_le _
  | .dispatch x fs args rets => by rw [walk1, pick_pops]; exact Nat.zero_le _
  | .ret _ => by rw [walk1]; exact Nat.zero_le _

/-- **A block's path pops itself at most `fnPops`.** -/
theorem walk_pops : ∀ ss : List Stmt, popsSize (evPops rd σ (outEvents (walk σ ss))) ≤ fnPops ss
  | [] => by rw [walk]; exact Nat.zero_le _
  | s :: ss => by
    rw [walk, fnPops]
    exact Nat.le_trans (outEvents_seq _ _) (Nat.add_le_add (walk1_pops s) (walk_pops ss))

theorem arms_pops (x : V) : ∀ (j : Nat) (as : List (List Stmt)), popsSize (evPops rd σ (outEvents (walkArms σ x j as))) ≤ armsPops as
  | _, [] => by rw [walkArms]; exact Nat.zero_le _
  | j, a :: as => by
    rw [walkArms, armsPops]
    split
    · exact Nat.le_trans (walk_pops a) (Nat.le_max_left _ _)
    · exact Nat.le_trans (arms_pops x (j + 1) as) (Nat.le_max_right _ _)
end

/-- The size of the callees' entries. -/
def kidsSize (ks : List (List Pop)) : Nat := (ks.map popsSize).sum

theorem headD_tail (ks : List (List Pop)) : popsSize (ks.headD []) + kidsSize ks.tail = kidsSize ks := by
  cases ks with
  | nil => rfl
  | cons k ks => rfl

theorem splice_size : ∀ (es : List Ev) (ks : List (List Pop)), popsSize (splice rd σ es ks) ≤ popsSize (evPops rd σ es) + kidsSize ks
  | [], _ => Nat.zero_le _
  | .atom a :: es, ks => by
    have h : evPops rd σ (.atom a :: es) = a.pops rd σ ++ evPops rd σ es := rfl
    have := splice_size es ks
    rw [splice, h, popsSize_append, popsSize_append]
    omega
  | .inK _ :: es, ks => splice_size es ks
  | .call .. :: es, ks => by
    have := splice_size es ks.tail
    have := headD_tail ks
    rw [splice, popsSize_append]
    show _ ≤ popsSize (evPops rd σ es) + kidsSize ks
    omega
  | .skip .. :: es, ks => by
    have := splice_size es ks.tail
    have := headD_tail ks
    rw [splice, popsSize_append]
    show _ ≤ popsSize (evPops rd σ es) + kidsSize ks
    omega

variable {P : LeanVM.Guest.Core.Program} {fs : FnId → Nat} {c : Nat}

theorem events_pops (hP : ∀ f fn, P.find? f = some fn → fnPops fn.body ≤ c * fs f) (f : FnId) (bufs : List Nat) (kids : List LeanVM.Guest.Memory.Tree) :
    popsSize (evPops rd σ ((LeanVM.Guest.Memory.Tree.node f σ bufs kids).events P)) ≤ c * fs f := by
  rw [LeanVM.Guest.Memory.Tree.events]
  show popsSize (evPops rd σ (match P.find? f with
    | some fn => match walk σ fn.body with
      | .ret es _ => es
      | _ => []
    | none => [])) ≤ _
  cases hf : P.find? f with
  | none => exact Nat.zero_le _
  | some fn =>
    have h := walk_pops (rd := rd) (σ := σ) fn.body
    have hc := hP f fn hf
    dsimp only
    cases hw : walk σ fn.body with
    | ret es vs => rw [hw] at h; exact Nat.le_trans h hc
    | _ => exact Nat.zero_le _

mutual
theorem tree_pops_le (hP : ∀ f fn, P.find? f = some fn → fnPops fn.body ≤ c * fs f) : ∀ t : LeanVM.Guest.Memory.Tree, popsSize (t.pops P rd) ≤ c * t.total fs
  | .node f σ bufs kids => by
    have h1 := splice_size (rd := rd) (σ := σ) ((LeanVM.Guest.Memory.Tree.node f σ bufs kids).events P) (LeanVM.Guest.Memory.Tree.popsKids P rd kids)
    have h2 := events_pops (rd := rd) (σ := σ) hP f bufs kids
    have h3 := popsKids_le hP kids
    rw [LeanVM.Guest.Memory.Tree.pops, LeanVM.Guest.Memory.Tree.total, Nat.mul_add, Nat.mul_add]
    omega
  | .phantom .. => by rw [LeanVM.Guest.Memory.Tree.pops]; exact Nat.zero_le _

theorem popsKids_le (hP : ∀ f fn, P.find? f = some fn → fnPops fn.body ≤ c * fs f) : ∀ ks : List LeanVM.Guest.Memory.Tree, kidsSize (LeanVM.Guest.Memory.Tree.popsKids P rd ks) ≤ c * LeanVM.Guest.Memory.Tree.totalKids fs ks
  | [] => by rw [LeanVM.Guest.Memory.Tree.popsKids]; exact Nat.zero_le _
  | k :: ks => by
    have h1 := tree_pops_le hP k
    have h2 := popsKids_le hP ks
    have h : kidsSize (LeanVM.Guest.Memory.Tree.popsKids P rd (k :: ks)) = popsSize (k.pops P rd) + kidsSize (LeanVM.Guest.Memory.Tree.popsKids P rd ks) := by rw [LeanVM.Guest.Memory.Tree.popsKids]; rfl
    rw [h, LeanVM.Guest.Memory.Tree.totalKids, Nat.mul_add]
    omega
end

/-- **A call tree pops at most `c` times its words.** -/
public theorem pops_le (hP : ∀ f fn, P.find? f = some fn → fnPops fn.body ≤ c * fs f) (t : LeanVM.Guest.Memory.Tree) : popsSize (t.pops P rd) ≤ c * t.total fs := tree_pops_le hP t

end ProverGuest

#guard_axioms ProverGuest.pops_le
