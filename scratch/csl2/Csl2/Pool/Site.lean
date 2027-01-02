import Csl2.Pool.Logic

/-!
# One opening against one worker: ownership, handed over at the flag's flush

The invariant `Inv` is the ownership of the claim's bytes `X = rd ∪ wr`, CLEAN (no entry on them in any buffer:
every thread reads memory there) or DIRTY (entries in the owner's buffer only: the owner reads them by forwarding):

- `Pre0`, before the publication: thread 0 owns `X`, dirty (what it stored before the opening), and the opening's
  stores are in its buffer; the entry word is closed in MEMORY, so no join succeeds;
- the publication is the FLUSH of the store to the entry word: it lands only when every older entry of thread 0 has
  (they are plain: `plain_first`), so at that moment `X` is clean and holds what thread 0 saw (`Agree X m V`);
- `Pub`, after: the pool holds `X` clean until a `lock xadd` of the counter gets `0` (the ghost `cl`: the claimer);
  the claimer owns `X`, dirty in its own buffer, and runs the claim on its view (`ClaimAt`: a prefix of a
  sequential run from `V`); the worker gives `X` back by its `lock inc` of `exited`, which drains its buffer, its
  streaming stores too; thread 0 takes it when it reads `exited` at the joins it closed the entry word with.
-/

namespace Csl2.Pool

open ProverAsm.Threads

variable (S : Site) (V : Mem)

def cnt (p : Prop) [Decidable p] : UInt8 := if p then 1 else 0

/-- The worker has joined (or joins at its `lock cmpxchg` just taken). -/
def Wj (pW : Nat) (rW : Regs) : Prop := 5 ≤ pW ∨ (pW = 4 ∧ rW 2 = 1)

instance (pW : Nat) (rW : Regs) : Decidable (Wj pW rW) := by unfold Wj; infer_instance

/-- The entry names the byte `a`. -/
def Names (a : Addr) (e : Ent) : Prop := ∃ x ∈ e.bytes, x.1 = a

/-- The opening's store to the entry word (the flag). -/
def E0 : Ent := ⟨[(S.ent, some 0)], false, false⟩

/-- The buffer's entries are on `wr`. -/
def OnWr (b : List (List Ent)) : Prop := ∀ e ∈ b.flatten, ∀ x ∈ e.bytes, S.wr x.1

/-- The claim's places, its exit included. -/
def inCC (pc : Nat) : Prop := S.c0 ≤ pc ∧ pc ≤ S.c1

/-- **A claim under way**: the view agrees on `X` with a state of the claim's sequential run from `V`. -/
def ClaimAt (pc : Nat) (r : Regs) (v : Mem) : Prop :=
  ∃ r0 m1, SeqRun S (S.c0, r0, V) (pc, r, m1) ∧ Agree S.X v m1

/-- **Before the publication**: thread 0 owns `X` (its view agrees with `V`), the entry word closed in memory. -/
structure Pre0 (pD pW : Nat) (rW : Regs) (b0 b1 : List (List Ent)) (m : Mem) : Prop where
  hpD : pD ≤ 3
  closed : get m S.ent &&& 0x80 ≠ 0
  hpW : pW ≤ 1
  w1 : pW = 1 → rW 0 &&& 0x80 ≠ 0
  b1 : b1 = []
  fenced : Fenced b0
  onXW : ∀ e ∈ b0.flatten, ∀ x ∈ e.bytes, S.X x.1 ∨ x.1 = S.ctr ∨ x.1 = S.exi ∨ x.1 = S.ent
  d0 : DisjG b0
  noE : pD ≤ 2 → ∀ e ∈ b0.flatten, ¬ Names S.ent e
  last : pD = 3 → ∃ b c, b0 = b ++ [E0 S] :: c ∧ c.flatten = [] ∧ ∀ e ∈ b.flatten, ¬ Names S.ent e
  view : Agree S.X (vw m b0) V
  vctr : 1 ≤ pD → get (vw m b0) S.ctr = 0
  vexi : 2 ≤ pD → get (vw m b0) S.exi = 0
  frame : ∀ q, ¬ S.X q → ¬ S.W q → m q = V q

/-- **After the publication.** `cl`: nobody has claimed (`none`), thread 0 has (`some false`), the worker has
(`some true`). -/
structure Pub (pD : Nat) (rD : Regs) (pW : Nat) (rW : Regs) (cl : Option Bool) (b0 b1 : List (List Ent))
    (m : Mem) : Prop where
  hpD : (3 ≤ pD ∧ pD ≤ 9) ∨ inCC S pD
  hpW : pW ≤ 8 ∨ inCC S pW
  wr0 : OnWr S b0
  wr1 : OnWr S b1
  d0 : DisjG b0
  d1 : DisjG b1
  e0 : b0.flatten = [] ∨ (cl = some false ∧ (inCC S pD ∨ pD = 6))
  e1 : b1.flatten = [] ∨ (cl = some true ∧ (inCC S pW ∨ pW = 7))
  ctr : get m S.ctr = cnt (5 ≤ pD) + cnt (6 ≤ pW)
  exi : get m S.exi = cnt (pW = 8)
  ent : get m S.ent = cnt (Wj pW rW) ||| (if 7 ≤ pD ∧ pD ≤ 9 then 0x80 else 0)
  w1 : pW = 1 → rW 0 = 0 ∨ rW 0 &&& 0x80 ≠ 0
  w23 : (pW = 2 ∨ pW = 3) → rW 0 = 0 ∧ (pW = 3 → rW 1 = 1)
  clN : cl = none ↔ (¬ 5 ≤ pD ∧ ¬ 6 ≤ pW)
  clD : cl = some false → 5 ≤ pD
  clW : cl = some true → 6 ≤ pW
  rd5 : pD = 5 → (rD 0 = 0 ↔ cl = some false)
  rw6 : pW = 6 → (rW 3 = 0 ↔ cl = some true)
  dC : inCC S pD → cl = some false
  wC : inCC S pW → cl = some true
  xN : cl = none → Agree S.X m V
  xD : cl = some false → (pD = 5 → Agree S.X m V) ∧ (inCC S pD → ClaimAt S V pD rD (vw m b0)) ∧
    (6 ≤ pD ∧ pD ≤ 9 → S.Post (vw m b0))
  xW : cl = some true → (pW = 6 → Agree S.X m V) ∧ (inCC S pW → ClaimAt S V pW rW (vw m b1)) ∧
    (pW = 7 → S.Post (vw m b1)) ∧ (pW = 8 → S.Post m)
  j : 7 ≤ pD ∧ pD ≤ 9 → rD 1 = cnt (Wj pW rW)
  r2 : (pD = 8 ∨ pD = 9) → rD 2 = 0 ∨ (rD 2 = 1 ∧ pW = 8)
  r9 : pD = 9 → rD 2 = rD 1 &&& 0x7f
  b8 : pW = 8 → b1 = []
  n1 : cl ≠ some true → b1 = []
  w4 : pW = 4 → rW 2 = 0 ∨ rW 2 = 1
  b0n : 7 ≤ pD ∧ pD ≤ 9 → b0 = []
  frame : ∀ q, ¬ S.X q → ¬ S.W q → m q = V q

/-- **The site's invariant**: the two threads, no other, and `Pre0` or `Pub`. -/
def Inv (St : Sys TL Mem Ent Unit) : Prop :=
  ∃ pD rD pW rW cl, St.thr 0 = some ⟨⟨false, pD, rD⟩, 0, .run⟩ ∧ St.thr 1 = some ⟨⟨true, pW, rW⟩, 0, .run⟩ ∧
    (∀ j, 2 ≤ j → St.thr j = none ∧ St.buf j = []) ∧
    ((Pre0 S V pD pW rW (St.buf 0) (St.buf 1) St.mem ∧ cl = none) ∨
      Pub S V pD rD pW rW cl (St.buf 0) (St.buf 1) St.mem)

end Csl2.Pool
