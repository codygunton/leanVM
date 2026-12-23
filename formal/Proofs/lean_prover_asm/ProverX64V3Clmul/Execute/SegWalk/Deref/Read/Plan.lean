module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Seg
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: what holds at each cut

The piece runs on `RowKit`'s frame from its entry `E` (`RowKit.RC`, the machine `c.s` at `r.m`).
At each cut of `Read.Cuts` the machine is on its segment (`RowKit.RC.Seg`) as a stage of
`read(a1)` (`ReadK`'s `read_own`, `read_not_own`):

| cuts | model |
|---|---|
| `E` | `s` |
| `P`, `Co` | `s.ensure a1` (own) |
| `O`, `Cv` | `over a1` of it (not own) |
| `Q`, `O2` | `afterOver s a1` |
| `F`, `G`, `H` | its cell's count raised (`cntOver`) |
| `X`, `W` | `(s.read a1).2.2`, `p = (s.read a1).1` in the ghosts 25, 26, 28 |

Every cut keeps `Base`: `a1` (ghost 12, R12), `o2`'s word (13, R13), `pc + 2` (7, RBP), `o3`
(54, `48(%rsp)`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver readOwn readOver)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC anyE OverAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell maxCells cellAt)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- An over cell's count raised, as `bump` writes it through `over`'s reference. -/
def cntOver (t : SegMem GPow) (c : Nat) : SegMem GPow :=
  t.setSlot c { (t.over c).1 with count := (t.over c).1.count + 1 }

/-- The ghosts `25`, `26`, `28` hold `v`'s lanes. -/
def LanesAt (g : Nat → BitVec 64) (v : LeanVM.Parameters.E) : Prop :=
  g 25 = v.c0.lane.toBitVec ∧ g 26 = v.c1.lane.toBitVec ∧ g 28 = v.c2.lane.toBitVec

/-- **The piece's context**: `RowKit`'s, the handler's op `Deref { o1, o2, o3, mode }` and the cell
`a1 = fp + o1`. -/
structure RD where
  r : RC
  o1 : Nat
  o2 : Nat
  o3 : Nat
  mode : DerefMode
  a1 : Nat

namespace RD

variable [Kraken.Labels] (d : RD)

/-- The model's machine at the piece's entry. -/
abbrev s : SegMem GPow := d.r.s

/-- The word read. -/
def p : LeanVM.Parameters.E := (d.s.read d.a1).1

/-- The machine after the read. -/
def sR : SegMem GPow := (d.s.read d.a1).2.2

/-- **The ghosts every cut keeps**: `a1` (R12), `o2`'s word (R13), `pc + 2` (RBP) as at the
piece's entry, `o3`. -/
def Base (g : Nat → BitVec 64) : Prop :=
  g 12 = BitVec.ofNat 64 d.a1 ∧ g 13 = reg d.r.m .r13 ∧ g 7 = reg d.r.m .rbp ∧
    g 54 = BitVec.ofNat 64 d.o3

/-- **The machine on its segment as `sc`**, the tables' facts `X`. -/
def SegQ (sc : SegMem GPow) (X : RtState → SegHdrs → Option GPowHdr → Prop)
    (m : MachineData) : Prop :=
  ∃ σc hc tbc, d.r.Seg σc hc sc tbc m ∧ X σc hc tbc

/-- The own test of `a1` passed, its page in range; the own range's ends, `used`, the page
table's slot. -/
def OwnF (g : Nat → BitVec 64) : Prop :=
  d.s.own d.a1 = true ∧ d.a1 / pageCells < d.r.c.n ∧
    g 40 = BitVec.ofNat 64 d.s.seg.own.1.1 ∧ g 41 = BitVec.ofNat 64 d.s.seg.own.1.2 ∧
    g 44 = BitVec.ofNat 64 (max d.s.seg.used (d.a1 + 1)) ∧
    g 60 = d.r.c.pgt + BitVec.ofNat 64 (8 * (d.a1 / pageCells))

/-- `over(a1)`'s cell after `ensure`. -/
def x0 : Cell := ((d.s.ensure d.a1).over d.a1).1

/-- `over(a1)`'s machine after `ensure`. -/
def sO : SegMem GPow := ((d.s.ensure d.a1).over d.a1).2

/-- After the copy (not own). -/
def sA : SegMem GPow := afterOver d.s d.a1

/-- The overlay cell's count raised. -/
def sC : SegMem GPow := cntOver d.sA d.a1

/-- The pending counts' push: their room (`full` whether there is none), `nbump`, the length. -/
def PushF (full : Bool) (g : Nat → BitVec 64) (h : SegHdrs) : Prop :=
  (full = true ↔ d.sC.seg.pending.size = h.x.pending.cap.toNat) ∧
    g 47 = BitVec.ofNat 64 d.sC.seg.nbump ∧ g 48 = BitVec.ofNat 64 d.sC.seg.pending.size

/-! ## The cuts' facts -/

def qE (g : Nat → BitVec 64) (m : MachineData) : Prop := d.Base g ∧ d.SegQ d.s anyE m

def qV (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.SegQ (d.s.ensure d.a1) anyE m ∧ d.s.own d.a1 = false

def qP (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.SegQ (d.s.ensure d.a1) anyE m ∧ d.OwnF g

def qCo (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.qP g m ∧ g 63 = cellAddr d.r.c.pg d.a1

def qO (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧
    d.SegQ d.sO (fun _ hc _ ↦ OverAt hc d.a1 (g 46)) m ∧ CellAt m.dmem (g 46) d.x0

def qCv (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧
    d.SegQ d.sO (fun _ hc _ ↦ OverAt hc d.a1 (g 63)) m ∧ CellAt m.dmem (g 63) d.x0 ∧
    g 40 = BitVec.ofNat 64 d.s.seg.own.1.1 ∧ g 41 = BitVec.ofNat 64 d.s.seg.own.1.2 ∧
    g 44 = BitVec.ofNat 64 (max d.s.seg.used (d.a1 + 1))

def qQ (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧ d.SegQ d.sA anyE m ∧ LanesAt g d.p

def qO2 (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧
    d.SegQ d.sA (fun _ hc _ ↦ OverAt hc d.a1 (g 63)) m ∧ CellAt m.dmem (g 63) d.x0 ∧
    LanesAt g d.p

def qG (full : Bool) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧ d.SegQ d.sC (fun _ hc _ ↦ d.PushF full g hc) m ∧
    LanesAt g d.p

def qH (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.s.own d.a1 = false ∧
    d.SegQ d.sC (fun _ hc _ ↦ d.PushF false g hc ∧ g 49 = hc.x.pending.ptr ∧
      g 61 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * d.sC.seg.pending.size)) m ∧
    LanesAt g d.p

/-- At `X` and `W`: the read done, `p`'s lanes. -/
def qX (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  d.Base g ∧ d.SegQ d.sR anyE m ∧ LanesAt g d.p

/-! ## The goal -/

/-- `ReadSpec`'s end. -/
def Goal [Host] (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 5456) ∧ ∃ pAddr p s1, readE d.r.c.s d.r.c.fp d.o1 = .ok (pAddr, p, s1) ∧
    A2Pre d.r.c d.o2 d.o3 d.mode pAddr p s1 st.data) ∨
  (∃ e ∈ readErrExits, st.pc = Host.addrOf (k + e) ∧ ∃ f, readE d.r.c.s d.r.c.fp d.o1 = .error f ∧
    OpErrOut d.r.c (fw d.r.c) (faultTag f) e st.data) ∨ AtStop st

/-- `grow_one`'s copy for the pending counts' `Vec<(u8, u32)>`. -/
def pendGrowLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecThmEE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

end RD

/-- **What the steps assume**: the code placed at `k`, `RowKit`'s precondition with the handler's
`fw` and the machine `c.s`; the callees' contracts (`over`, the pending counts' `grow_one`,
`ExecError::new`); the cell `a1 = fp + o1` below `MAX_CELLS`, the machine's counts `3` below
`2^32`, `nbump = 0`; the registers and the frame words the later pieces read, at the entry. -/
structure Hyp [Host] (k : Nat) (d : RD) : Prop where
  placed : Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k
  pre : d.r.Pre
  fw : d.r.fw = fw d.r.c
  s : d.r.s = d.r.c.s
  over : OverSpec d.r.c.rt d.r.c.S
  grow : ProverAsm.Statement.RawVec.GrowOneSpecFor RD.pendGrowLabel 8 4 d.r.c.rt d.r.c.S
  errNew : ExecErrorNewSpec d.r.c.rt d.r.c.S
  cell : cellAt d.r.c.fp d.o1 = .ok d.a1
  fit : CountsFit 3 d.r.c.s
  nbump : d.r.c.s.seg.nbump = 0
  r12 : reg d.r.m .r12 = BitVec.ofNat 64 d.a1
  r13 : (reg d.r.m .r13).toNat % 2 ^ 32 = d.o2
  rbp : (reg d.r.m .rbp).toNat = d.r.c.pc + 2
  o3W : WordAt d.r.m.dmem (d.r.c.R + 48#64) 8 d.o3
  modeW : WordAt d.r.m.dmem (d.r.c.R + 144#64) 1 (modeByte d.mode)
  fp64W : WordAt d.r.m.dmem (d.r.c.R + 64#64) 8 d.r.c.fp
  c27 : WordAt d.r.m.dmem (d.r.c.R + 96#64) 8 27 ∧ WordAt d.r.m.dmem (d.r.c.R + 104#64) 8 0
  progW : WordAt d.r.m.dmem (d.r.c.R + 88#64) 8 d.r.c.prog
  cacheW : WordAt d.r.m.dmem (d.r.c.R + 496#64) 8 (d.r.c.sa + 192#64).toNat
  fpW : WordAt d.r.m.dmem (d.r.c.R + 124#64) 4 d.r.c.fp

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
