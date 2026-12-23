module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Model

/-!
# An opcode handler's row (x86-64): the drain's context and facts

The row's context `DC` is a row piece's (`RC`), the table's instance `T` (`DT`) and the machine
`sD` at the drain's start (`tagCut`): `bump`'s for `Xor`/`Mul`, `Set` and `Deref`, the reads' for
`Jump`. From the drain's start the code moves the pending counts `P0 = sD.pending` into the
fixups, one pass of the loop each, as rows of table `t`'s next row: the model's `drained t i`. It
first sets the pending counts' length `0`, so in the model the pending counts are empty
throughout, while their bytes stay in their block, which the loop reads: the pending counts'
header `ph` (fixed from `tagCut` on) and `PendingAt` of `P0` at its pointer.

- `SegQ`: the machine on its segment;
- `qTag`: the drain's start, the pending counts' length as `T.lenS` reads it;
- `D i`: the machine after `i` passes; `PendIn ph d`: the pending counts' block at `ph.ptr` holds
  `P0`;
- `qLoop ph i`, `qGrown ph i`, `qBody ph i`: the loop's head, after `grow_one<Fixup>`, a fixup's
  store, at pass `i`;
- `qDrained`: the drain's end, `D N`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The row's context**: the piece's (`RC`), the table's instance `T`, the machine `sD` at the
drain's start, its rows' counts the piece's entry's. -/
structure DC extends RC where
  T : DT
  Tok : T.Ok
  sD : SegMem GPow
  rowsD : sD.seg.rows = s.seg.rows

/-- No facts on the tables. -/
def anyE : RtState → SegHdrs → Option GPowHdr → Prop := fun _ _ _ ↦ True

namespace DC

variable (r : DC)

/-- The table. -/
abbrev t : Nat := r.T.t

/-- The pending counts the drain moves. -/
abbrev P0 : Array (Nat × Nat) := r.sD.seg.pending

/-- **The machine after `i` passes of the drain.** -/
abbrev D (i : Nat) : SegMem GPow := r.sD.drained r.t i

variable [Kraken.Labels]

/-- **The machine on its segment as `sc`**, the tables' facts `E`. -/
def SegQ (sc : SegMem GPow) (E : RtState → SegHdrs → Option GPowHdr → Prop)
    (d : MachineData) : Prop :=
  ∃ σc hc tbc, r.Seg σc hc sc tbc d ∧ E σc hc tbc

/-- **The drain's start**: the machine on its segment as `sD`, the pending counts' length as the
code reads it (`T.lenS`). -/
def qTag [Host] (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.SegQ r.sD anyE d ∧ r.T.lenS.eval ((tagCut r.T).envAt k g d) = BitVec.ofNat 64 r.P0.size

/-- The pending counts' block with room for them, at `ph.ptr`, holds `P0`. -/
def PendIn (ph : VecHdr) (d : MachineData) : Prop :=
  r.P0.size ≤ ph.cap.toNat ∧ PendingAt d.dmem ph.ptr r.P0

/-- The machine on its segment as `sc`, the pending counts' header `ph`, their bytes `P0`. -/
def SegP (ph : VecHdr) (sc : SegMem GPow) (E : SegHdrs → Prop) (d : MachineData) : Prop :=
  ∃ σc hc tbc, r.Seg σc hc sc tbc d ∧ hc.x.pending = ph ∧ r.PendIn ph d ∧ E hc

/-- The drain's ghosts at pass `i`: the cursor past pending count `i`, the fixups' length,
`12 len + 9`, the pending counts' end, the row's index. -/
def LoopG (ph : VecHdr) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 41 = ph.ptr + BitVec.ofNat 64 (8 * (i + 1)) ∧
    g 42 = BitVec.ofNat 64 (r.D i).seg.fixups.size ∧
    g 43 = BitVec.ofNat 64 (12 * (r.D i).seg.fixups.size + 9) ∧
    g 44 = ph.ptr + BitVec.ofNat 64 (8 * r.P0.size) ∧ g 45 = BitVec.ofNat 64 (r.sD.seg.rows r.t)

/-- **The drain's head at pass `i`.** -/
def qLoop (ph : VecHdr) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < r.P0.size ∧ r.SegP ph (r.D i) (fun _ ↦ True) d ∧ r.LoopG ph i g

/-- **After `grow_one<Fixup>`**: room for the fixup; the pending count `i`'s place and cell. -/
def qGrown (ph : VecHdr) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hi : i < r.P0.size,
    r.SegP ph (r.D i) (fun hc ↦ (r.D i).seg.fixups.size < hc.x.fixups.cap.toNat) d ∧
    r.LoopG ph i g ∧ g 46 = BitVec.ofNat 64 r.P0[i].1 ∧ g 47 = BitVec.ofNat 64 r.P0[i].2

/-- **A fixup's store at pass `i`**: its slot (ghost 26, `fixups.ptr + 12 len`). -/
def qBody (ph : VecHdr) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hi : i < r.P0.size,
    r.SegP ph (r.D i) (fun hc ↦ (r.D i).seg.fixups.size < hc.x.fixups.cap.toNat ∧
      g 26 = hc.x.fixups.ptr + BitVec.ofNat 64 (12 * (r.D i).seg.fixups.size)) d ∧
    r.LoopG ph i g ∧ g 46 = BitVec.ofNat 64 r.P0[i].1 ∧ g 47 = BitVec.ofNat 64 r.P0[i].2

/-- **The drain's end**: every pending count moved, the row's index at `48(%rsp)` (ghost 45). -/
def qDrained (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.SegQ (r.D r.P0.size) anyE d ∧ g 45 = BitVec.ofNat 64 (r.sD.seg.rows r.t)

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
