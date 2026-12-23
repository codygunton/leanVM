module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Edge

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: what holds at each cut

The model's stages of `bump(ac)` (`segments.rs:659`) from the piece's machine `s`:

| cuts | model |
|---|---|
| `entry` | `s` |
| `pageCut`, `cellCut` | `s1 = s.ensure ac`, `ac` own |
| `overRet` | `sO`, `over`'s machine of `s1`, `ac` not own |
| `pendCut`, `pendStore` | `sC`, the overlay cell's count raised |
| `tagCut` | `sB = (s.bump ac).2` |

Each cut's facts are `q*`: the machine on its segment as the stage (`SegQ`) and the ghosts the
edges give. `Goal` is `RowSpec`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- An overlay bucket of the tables `h` holds cell `c`, its cell at `x`. -/
def OverAt (h : SegHdrs) (c : Nat) (x : BitVec 64) : Prop :=
  ∃ i ≤ h.x.over.mask, (h.x.over.ctrl i).toNat < 0x80 ∧ h.x.over.key i = c ∧
    x = bucketAt h.x.overCtrl i + 8#64

/-- No facts on the tables. -/
def anyE : RtState → SegHdrs → Option GPowHdr → Prop := fun _ _ _ ↦ True

/-- The op's table's cuts: `XOR`'s or `MUL`'s. -/
def tblOf (isXor : Bool) : Tbl := if isXor then xorT else mulT

namespace RC

variable [Kraken.Labels] (r : RC)

/-! ## The model's stages -/

/-- `ensure(ac)`. -/
def s1 : SegMem GPow := r.s.ensure r.ac

/-- `over(ac)`'s cell and machine. -/
def x0 : Cell := (r.s1.over r.ac).1
def sO : SegMem GPow := (r.s1.over r.ac).2

/-- The overlay cell's count raised. -/
def sC : SegMem GPow := r.sO.setSlot r.ac { r.x0 with count := r.x0.count + 1 }

/-- `bump(ac)`. -/
def sB : SegMem GPow := (r.s.bump r.ac).2

/-- The op's table. -/
def T : Tbl := tblOf r.isXor

/-- **The machine on its segment as `sc`**, the tables' facts `E`. -/
def SegQ (sc : SegMem GPow) (E : RtState → SegHdrs → Option GPowHdr → Prop)
    (d : MachineData) : Prop :=
  ∃ σc hc tbc, r.Seg σc hc sc tbc d ∧ E σc hc tbc

/-! ## The cuts' facts -/

def qE (_ : Nat → BitVec 64) (d : MachineData) : Prop := r.SegQ r.s anyE d

/-- The own cell's page in range, its page's pointer's slot (ghost 21). -/
def qPage (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.s.own r.ac = true ∧ r.ac / pageCells < r.c.n ∧ r.SegQ r.s1 anyE d ∧
    g 21 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / pageCells))

/-- The own cell (ghost 22) and its page (31). -/
def qCell (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.s.own r.ac = true ∧ r.ac / pageCells < r.c.n ∧ r.SegQ r.s1 anyE d ∧
    g 31 = r.c.pg (r.ac / pageCells) ∧ g 22 = cellAddr r.c.pg r.ac

/-- `over`'s cell (ghost 23) in its bucket. -/
def qOver (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.s.own r.ac = false ∧ r.SegQ r.sO (fun _ hc _ ↦ OverAt hc r.ac (g 23)) d ∧
    CellAt d.dmem (g 23) r.x0

/-- The pending count's room: the length (ghost 36), `nbump` (37). -/
def qPend (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.s.own r.ac = false ∧
    r.SegQ r.sC (fun _ hc _ ↦ r.sC.seg.pending.size < hc.x.pending.cap.toNat) d ∧
    g 36 = BitVec.ofNat 64 r.sC.seg.pending.size ∧ g 37 = BitVec.ofNat 64 r.sC.seg.nbump

/-- The pending counts' pointer (ghost 39). -/
def qPendS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.s.own r.ac = false ∧
    r.SegQ r.sC (fun _ hc _ ↦ r.sC.seg.pending.size < hc.x.pending.cap.toNat ∧
      g 39 = hc.x.pending.ptr) d ∧
    g 36 = BitVec.ofNat 64 r.sC.seg.pending.size ∧ g 37 = BitVec.ofNat 64 r.sC.seg.nbump

/-- `bump(ac)` done, the op's table's drain next. -/
def qTag (_ : Nat → BitVec 64) (d : MachineData) : Prop := r.SegQ r.sB anyE d

/-- **`RowSpec`'s goal.** -/
def Goal [Host] (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧
    OpNext r.c (fw r.c) (rowOut r.isXor r.s r.ac) (r.c.pc + 1) r.c.fp st.data) ∨ AtStop st

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
