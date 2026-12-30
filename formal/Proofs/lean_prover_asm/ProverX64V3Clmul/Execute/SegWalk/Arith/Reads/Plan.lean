module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Product
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: what holds at each cut

The machine at each cut of `Reads.Cuts` is on its segment as a model state (`RC.Seg`), a stage of
`read a`, `read b` (`readsOut`):

| cuts | model |
|---|---|
| `E` | `s` |
| `P1`, `C1o`, `V1` | `s.ensure aa` |
| `O1`, `C1v` | `over aa` of it |
| `Q1`, `O2` | `afterOver s aa` (`ReadK`) |
| `G1`, `F1`, `H1` | its cell's count raised (`cntOver`) |
| `J` | `sJ`: `read a` but its `nbump` |
| `P2` ... `H2` | the same of `s2 = (s.read aa).2.2`, `ab` |
| `M`, `A`, `B`, `X` | `readsOut` |

with the ghosts the edges give (`Reads.Walks`): the own range's ends (40, 41), `used` (44, 45),
the page table's slot (60), the cell (63, 46), the push's (47, 48, 49, 61), `a`'s lanes (25 to 27),
`b`'s (22 to 24), the value's (50 to 52). Each cut's facts are `Q*`; `Goal` is `ReadsSpec`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver readOwn readOver)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.FieldE (F192)
open LeanVM.Parameters

@[expose] public section

/-- A word's lanes. -/
def lanesOf (v : LeanVM.Parameters.E) : F192 :=
  ⟨v.c0.lane.toBitVec, v.c1.lane.toBitVec, v.c2.lane.toBitVec⟩

/-- The ghosts `i`, `i + 1`, `i + 2` hold `v`'s lanes. -/
def LanesAt (g : Nat → BitVec 64) (i j l : Nat) (v : LeanVM.Parameters.E) : Prop :=
  ⟨g i, g j, g l⟩ = lanesOf v

/-- An over cell's count raised, as `bump` writes it through `over`'s reference. -/
def cntOver (t : SegMem GPow) (c : Nat) : SegMem GPow :=
  t.setSlot c { (t.over c).1 with count := (t.over c).1.count + 1 }

/-- An overlay bucket of the tables `h` holds cell `c`, its cell at `x` (`over`'s result). -/
def OverAt (h : SegHdrs) (c : Nat) (x : BitVec 64) : Prop :=
  ∃ i ≤ h.x.over.mask, (h.x.over.ctrl i).toNat < 0x80 ∧ h.x.over.key i = c ∧
    x = bucketAt h.x.overCtrl i + 8#64

/-- No condition on the tables. -/
def anyH : SegHdrs → Prop := fun _ ↦ True

namespace RC

variable [Kraken.Labels] (r : RC)

/-! ## The model's stages -/

/-- After `read a`. -/
def s2 : SegMem GPow := (r.s.read r.aa).2.2

/-- After `read a` but its `nbump`. -/
def sJ : SegMem GPow := { r.s2 with seg.nbump := r.s.seg.nbump }

/-- After `read b`. -/
def sOut : SegMem GPow := (readsOut r.s r.aa r.ab).2.2

/-- After `read b` but its `nbump`. -/
def sK : SegMem GPow := { r.sOut with seg.nbump := r.s2.seg.nbump }

/-- The words. -/
def va : LeanVM.Parameters.E := (r.s.read r.aa).1
def vb : LeanVM.Parameters.E := (r.s2.read r.ab).1

/-! ## The cuts' facts -/

/-- The own test of `c` passed, its page in range; the ghosts of the own range's ends and of
`used` (`u`) as the model's. -/
def OwnF (t : SegMem GPow) (c u : Nat) (g : Nat → BitVec 64) : Prop :=
  t.own c = true ∧ c / pageCells < r.c.n ∧ g 40 = BitVec.ofNat 64 t.seg.own.1.1 ∧
    g 41 = BitVec.ofNat 64 t.seg.own.1.2 ∧ g u = BitVec.ofNat 64 (max t.seg.used (c + 1)) ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells))

/-- `over`'s result for `c` in the tables `h`, the ghost `x` its cell, which holds `t.over c`'s. -/
def OverF (t : SegMem GPow) (c : Nat) (x : Nat) (g : Nat → BitVec 64) (h : SegHdrs)
    (d : MachineData) : Prop :=
  OverAt h c (g x) ∧ CellAt d.dmem (g x) (t.over c).1

/-- The pending counts' push: their room (`full` whether there is none), `nbump`, the length. -/
def PushF (t : SegMem GPow) (full : Bool) (g : Nat → BitVec 64) (h : SegHdrs) : Prop :=
  (full = true ↔ t.seg.pending.size = h.x.pending.cap.toNat) ∧
    g 47 = BitVec.ofNat 64 t.seg.nbump ∧ g 48 = BitVec.ofNat 64 t.seg.pending.size

/-- `read c` from `t` (ghost of `c` `cg`, of `used` `u`), at each of its cuts. -/
def QE (_ : Nat → BitVec 64) (d : MachineData) : Prop := r.Seg r.s anyH d

def QV (t : SegMem GPow) (c : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg (t.ensure c) anyH d ∧ t.own c = false

def QP (t : SegMem GPow) (c u : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg (t.ensure c) anyH d ∧ r.OwnF t c u g

def QCo (t : SegMem GPow) (c u : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.QP t c u g d ∧ g 63 = cellAddr r.c.pg c

def QO (t : SegMem GPow) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg ((t.ensure c).over c).2 (fun h ↦ OverF (t.ensure c) c 46 g h d) d

def QCv (t : SegMem GPow) (c u : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg ((t.ensure c).over c).2 (fun h ↦ OverF (t.ensure c) c 63 g h d) d ∧
    g 40 = BitVec.ofNat 64 t.seg.own.1.1 ∧ g 41 = BitVec.ofNat 64 t.seg.own.1.2 ∧
    g u = BitVec.ofNat 64 (max t.seg.used (c + 1))

/-- After the copy to the frame, before the second `over`: the lanes `l` the word's. -/
def QQ (t : SegMem GPow) (c : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg (afterOver t c) anyH d

def QO2 (t : SegMem GPow) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg (afterOver t c) (fun h ↦ OverF (afterOver t c) c 63 g h d) d

def QG (t : SegMem GPow) (c : Nat) (full : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg (cntOver (afterOver t c) c) (PushF (cntOver (afterOver t c) c) full g) d

def QH (t : SegMem GPow) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t.own c = false ∧ r.Seg (cntOver (afterOver t c) c) (fun h ↦
    PushF (cntOver (afterOver t c) c) false g h ∧ g 49 = h.x.pending.ptr ∧
    g 61 = h.x.pending.ptr + BitVec.ofNat 64 (8 * (cntOver (afterOver t c) c).seg.pending.size)) d

/-! ## Each cut's facts -/

/-- `a`'s lanes in their ghosts (`64(%rsp)`, `72`, RBX). -/
def La (g : Nat → BitVec 64) : Prop := LanesAt g 25 26 27 r.va
/-- `b`'s lanes (`32(%rsp)`, `40`, R14). -/
def Lb (g : Nat → BitVec 64) : Prop := LanesAt g 22 23 24 r.vb
/-- `a`'s lanes and its count before the read (`144(%rsp)`). -/
def LaK (g : Nat → BitVec 64) : Prop := r.La g ∧ g 64 = BitVec.ofNat 64 (segCnt r.s r.aa)
/-- `b`'s lanes and its count before the read (`24(%rsp)`). -/
def LbK (g : Nat → BitVec 64) : Prop := r.Lb g ∧ g 65 = BitVec.ofNat 64 (segCnt r.s2 r.ab)

def qE (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QE g d
def qV1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QV r.s r.aa g d
def qP1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QP r.s r.aa 44 g d
def qC1o (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QCo r.s r.aa 44 g d
def qO1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QO r.s r.aa g d
def qC1v (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QCv r.s r.aa 44 g d
def qQ1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QQ r.s r.aa g d ∧ r.La g
def qO2 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QO2 r.s r.aa g d ∧ r.La g
def qF1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QG r.s r.aa true g d ∧ r.LaK g
def qG1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QG r.s r.aa false g d ∧ r.LaK g
def qH1 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QH r.s r.aa g d ∧ r.LaK g
def qJ (g : Nat → BitVec 64) (d : MachineData) : Prop := r.Seg r.sJ anyH d ∧ r.LaK g

def qV2 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QV r.s2 r.ab g d ∧ r.LaK g
def qP2 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QP r.s2 r.ab 45 g d ∧ r.LaK g
def qC2o (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QCo r.s2 r.ab 45 g d ∧ r.LaK g
def qO3 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QO r.s2 r.ab g d ∧ r.LaK g
def qC2v (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QCv r.s2 r.ab 45 g d ∧ r.LaK g
def qQ2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.QQ r.s2 r.ab g d ∧ r.LaK g ∧ r.Lb g
def qO4 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QO2 r.s2 r.ab g d ∧ r.LaK g ∧ r.Lb g
def qF2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.QG r.s2 r.ab true g d ∧ r.LaK g ∧ r.LbK g
def qG2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.QG r.s2 r.ab false g d ∧ r.LaK g ∧ r.LbK g
def qH2 (g : Nat → BitVec 64) (d : MachineData) : Prop := r.QH r.s2 r.ab g d ∧ r.LaK g ∧ r.LbK g

/-- `MUL`'s product, before it: the two words' lanes. -/
def qM (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg r.sOut anyH d ∧ r.isXor = false ∧ r.LaK g ∧ r.LbK g
/-- After the product's first part: the ghosts the edge `M` to `A` gives, from `M`'s
environment `eM`. -/
def qA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg r.sOut anyH d ∧ r.isXor = false ∧ ∃ eM : Env, (∀ j, g j = (sv σM j).eval eM) ∧
    r.LaK eM.vars ∧ r.LbK eM.vars
def qB (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg r.sOut anyH d ∧ r.isXor = false ∧ ∃ eM eA : Env, (∀ j, eA.vars j = (sv σM j).eval eM) ∧
    (∀ j, g j = (sv σA j).eval eA) ∧ r.LaK eM.vars ∧ r.LbK eM.vars
/-- At `put`'s entry: the value's lanes (50 to 52). -/
def qX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Seg r.sOut anyH d ∧ LanesAt g 50 51 52 (arithVal r.isXor r.va r.vb) ∧
    g 64 = BitVec.ofNat 64 (segCnt r.s r.aa) ∧ g 65 = BitVec.ofNat 64 (segCnt r.s2 r.ab)

omit [Kraken.Labels] in
variable {r} in
/-- `a`'s lanes and count kept. -/
theorem laK_keep {g g' : Nat → BitVec 64}
    (hk : g' 25 = g 25 ∧ g' 26 = g 26 ∧ g' 27 = g 27 ∧ g' 64 = g 64) (h : r.LaK g) : r.LaK g' := by
  unfold LaK La LanesAt at *
  rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  exact h

omit [Kraken.Labels] in
variable {r} in
/-- `b`'s lanes and count kept. -/
theorem lbK_keep {g g' : Nat → BitVec 64}
    (hk : g' 22 = g 22 ∧ g' 23 = g 23 ∧ g' 24 = g 24 ∧ g' 65 = g 65) (h : r.LbK g) : r.LbK g' := by
  unfold LbK Lb LanesAt at *
  rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  exact h

/-! ## The goal -/

/-- `ReadsSpec`'s end: `put`'s entry under `PutPre`, or a stop entry. -/
def Goal [Host] (ρ : RunCfg) (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9167) ∧ PutPre r.c r.isXor r.ac (cnts2 r.s r.aa r.ab)
    (readsOut r.s r.aa r.ab).2.2
    (arithVal r.isXor (readsOut r.s r.aa r.ab).1 (readsOut r.s r.aa r.ab).2.1) st.data) ∨ ρ.Stp st

/-- `grow_one`'s copy for the pending counts' `Vec<(u8, u32)>`. -/
def pendGrowLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecThmEE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- **What the steps assume**: the run `ρ` and the bytes that it holds for the piece, the code placed at `k`, the piece's precondition, the callees'
contracts (`over`, the pending counts' `grow_one`). -/
structure Hyp [Host] (ρ : RunCfg) (k : Nat) (r : RC) : Prop where
  ok : ρ.Ok
  full : ρ.Full
  hin : HIn ρ r.ctx
  placed : Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k
  pre : r.Pre
  /-- Room for one more count after `read a`. -/
  room2 : Room ρ (r.s.read r.aa).2.2 1 1
  over : OverE ρ r.c.rt r.c.S
  grow : GrowOneE ρ pendGrowLabel 8 4 r.c.rt r.c.S

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
