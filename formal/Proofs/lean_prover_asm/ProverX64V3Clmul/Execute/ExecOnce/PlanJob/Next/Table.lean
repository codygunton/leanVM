module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Facts

/-!
# `next` (x86-64): the table of cuts

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts (`Next.Facts`),
`μ c j` the measure each edge lowers, `Goal c j g st` what each step proves.

The measure: the lists left (`2 (hi - i)` steps of `W` per list, `front` above `outer` above
`list`), then, within a hint (below `W`), the tiers of `T`: the hint, the hash's loop (the bytes
left), the probe (the groups left, the matches left), the insert (the groups left).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow)

@[expose] public section

variable [Kraken.Labels]

/-- At the entry: the entry's state. -/
def Pe0 (c : NC) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

/-- **After `bcmp`**: the lowest match left's bucket holds a key as long as `s`; EAX `0` exactly
when it is `s`. -/
def CmpP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) (n : Nat) : Prop :=
  ∃ b < 16, (g 44).toNat.testBit b ∧ (∀ b' < b, ¬ (g 44).toNat.testBit b') ∧
    (c.h.t.key ((c.h.t.probeAt (strFoldHash s) n + b) &&& c.h.t.mask)).utf8ByteSize = s.utf8ByteSize ∧
    ((reg d .rax).setWidth 32 = 0#32 ↔
      c.h.t.key ((c.h.t.probeAt (strFoldHash s) n + b) &&& c.h.t.mask) = s)

/-- **The name found** (ghost 48 its index): the state before its pops' increment, the names `vn`
in `hn` and the table holding them; the hint's numbering the names with that index's pops one
more. -/
structure FoundS (c : NC) (g : Nat → BitVec 64) (d : MachineData) (σ' : RtState) (hn : VecHdr)
    (vn : List (String × Nat)) (ctrl : BitVec 64) (t : RawTable String Nat) : Prop where
  base : Base c g d
  hint : ∃ i j x, HintP c g i j x ∧
    numberOne c.names c.printing x =
      ((vn.modify (g 48).toNat (fun q ↦ (q.1, q.2 + 1)), c.printing), (g 48).toNat)
  idx : (g 48).toNat < vn.length
  reads : ∀ x, c.rd x → d.dmem.get? x = c.m0.dmem.get? x
  flag : WordAt d.dmem c.a.pr 1 c.printing.toNat
  vec : VecP c d hn vn
  tbl : TblP c d ctrl t (nameMap vn)
  rt : RtNow c.call σ' (hn.block 24 ++ HashTable.block 24 ctrl t.mask) d
  hole : HoleKept c.m0 d

/-- **The slot's byte stored**: memory the state's but for it, the key's `h2`; ghost 54 its old
byte. -/
def MirrorP (c : NC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s σ' hn ctrl t d0, InsS c g { d with dmem := d0 } s σ' hn (c.names ++ [(s, 0)]) ctrl t ∧
    1 ≤ t.growth ∧ g 49 = BitVec.ofNat 64 c.names.length ∧ StoreG g s t ctrl ∧
    d.dmem.get? (ctrl + g 53) = some (HashTable.h2 (strFoldHash s)) ∧
    (∀ x, x ≠ ctrl + g 53 → d.dmem.get? x = d0.get? x) ∧ d.df = false ∧ Kept d0 d.dmem

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => front
  | 2 => outer
  | 3 => list
  | 4 => hint
  | 5 => hashLoop
  | 6 => hashOdd
  | 7 => hashed
  | 8 => group
  | 9 => group0
  | 10 => hits
  | 11 => compared
  | 12 => found
  | 13 => absent
  | 14 => rehashed
  | 15 => grown
  | 16 => push
  | 17 => slot0
  | 18 => slotNext
  | 19 => slotHit
  | 20 => fixup
  | 21 => fixByte
  | 22 => store
  | 23 => mirror
  | _ => growCall

/-- Each cut's facts. -/
def fact (c : NC) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe0 c
  | 1 => fun g d ↦ PhA c g d ∧ ∃ i j, FrontP c g i j
  | 2 => fun g d ↦ PhA c g d ∧ ∃ i, OuterP c g i
  | 3 => fun g d ↦ PhA c g d ∧ ∃ i, OuterP c g i ∧ i < c.p.hi
  | 4 => fun g d ↦ PhA c g d ∧ ∃ i j x, HintP c g i j x
  | 5 => fun g d ↦ ∃ s k, HName c g d s ∧ LoopP c g s k
  | 6 => fun g d ↦ ∃ s, HName c g d s ∧ OddP c g s
  | 7 => fun g d ↦ ∃ s, HName c g d s ∧ HashedP g s
  | 8 => fun g d ↦ ∃ s n, HName c g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0
  | 9 => fun g d ↦ ∃ s n, HName c g d s ∧ ProbeP c g s n ∧ c.h.t.mask = 0
  | 10 => fun g d ↦ ∃ s n, HName c g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0 ∧ HitsP c g s n
  | 11 => fun g d ↦ ∃ s n, HName c g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0 ∧ HitsP c g s n ∧
      CmpP c g d s n
  | 12 => fun g d ↦ ∃ σ' hn vn ctrl t, FoundS c g d σ' hn vn ctrl t
  | 13 => fun g d ↦ ∃ s, HName c g d s ∧ g 36 = BitVec.ofNat 64 (strFoldHash s) ∧
      nameMap c.names s = none
  | 14 => fun g d ↦ ∃ s, PreP c g d s
  | 15 => fun g d ↦ ∃ s, PushP c g d s
  | 16 => fun g d ↦ ∃ s, PushP c g d s
  | 17 => fun g d ↦ ∃ s, PushedP c g d s fun _ _ ↦ True
  | 18 => fun g d ↦ ∃ s n, PushedP c g d s fun t ctrl ↦ SlotNextG g s t ctrl n
  | 19 => fun g d ↦ ∃ s n, PushedP c g d s fun t ctrl ↦ SlotHitG g s t ctrl n
  | 20 => fun g d ↦ ∃ s, PushedP c g d s (FixG g s)
  | 21 => fun g d ↦ ∃ s, PushedP c g d s (FixByteG g s)
  | 22 => fun g d ↦ ∃ s, PushedP c g d s (StoreG g s)
  | 23 => MirrorP c
  | _ => fun g d ↦ ∃ s, FullP c g d s

/-- Every cut's heap part: the bytes an allocator may hand out or the state's old blocks
(`Kit.Heapish`), so that the writes to the blocks' windows need no dirty range. -/
def heap (c : NC) (_ : Nat) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := Kit.Heapish c.call a

/-- A hint's weight. -/
abbrev W : Nat := 2 ^ 110

/-- A tier's weight within a hint. -/
abbrev T : Nat := 2 ^ 100

/-- The lists left, from the lists' cursor (ghost 27) and the end (28). -/
def listsLeft (g : Nat → BitVec 64) : Nat := ((g 28).toNat - (g 27).toNat) / 32

/-- The probe's group `n` (stride ghost 41)'s weight. -/
def grpW (g : Nat → BitVec 64) : Nat := (2 ^ 64 - (g 41).toNat / 16) * 2 ^ 20

/-- The measure. -/
def μ (_ : NC) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => W * (2 * 2 ^ 64 + 4)
  | 1, g, _ => W * (2 * listsLeft g + 1) + 9 * T
  | 2, g, _ => W * (2 * listsLeft g + 1)
  | 3, g, _ => W * (2 * listsLeft g)
  | 4, _, _ => 8 * T
  | 5, g, _ => 7 * T + (g 35).toNat + 2
  | 6, _, _ => 7 * T + 1
  | 7, _, _ => 7 * T
  | 8, g, _ => 5 * T + grpW g + 2 ^ 19
  | 9, g, _ => 5 * T + grpW g + 2 ^ 19
  | 10, g, _ => 5 * T + grpW g + 2 * ((g 44).toNat % 2 ^ 17) + 2
  | 11, g, _ => 5 * T + grpW g + 2 * ((g 44).toNat % 2 ^ 17) + 1
  | 12, _, _ => 0
  | 13, _, _ => 4 * T + 4
  | 14, _, _ => 4 * T + 3
  | 15, _, _ => 4 * T + 1
  | 16, _, _ => 4 * T
  | 17, _, _ => 3 * T + 2 ^ 67
  | 18, g, _ => 3 * T + (2 ^ 64 - (g 51).toNat / 16) * 4 + 2
  | 19, _, _ => 3 * T
  | 20, _, _ => 2 * T + 2
  | 21, _, _ => 2 * T + 1
  | 22, _, _ => 2 * T
  | 23, _, _ => T
  | _, _, _ => 4 * T + 2

/-- The return `NextSpec` asks for, or an allocation failure. -/
def Q (c : NC) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    NextPost c.rt c.S c.σ c.R c.e c.ls c.hp c.a c.p c.h c.names c.printing c.m0 st.data) ∨
    ProverAsm.Statement.AtAllocFailure st

end

@[expose] public section

variable [Host]

/-- From cut `j` at `st`: the return, an allocation failure, or a cut of lower measure. -/
def Goal (k : Nat) (c : NC) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Kit.Out c.call) (heap c j') (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
