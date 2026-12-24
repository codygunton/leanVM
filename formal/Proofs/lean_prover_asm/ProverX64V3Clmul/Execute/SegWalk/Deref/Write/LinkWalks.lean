module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.LinkCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.LinkCuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run
public meta import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `link`'s tail, the walks

The two walks of `link`'s tail (`Write.LinkCuts`): from `lkEnt` to the call of `Segment::link`
(`CallLeaf`: the call's edge to `lkRet`, ESI `a2`'s 8 bytes, EDX `a3`), from `lkRet` to `lkExit`
(`RetLeaf`), the edges' checks by `decide +kernel`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Lk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Deref.Write (lkEnt lkRet lkExit jt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (WalkOf)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg)

set_option Elab.async false

sym_walk wE := run code jt [lkRet.i] lkEnt.i lkEnt.S

sym_walk wR := run code jt [lkExit.i] lkRet.i lkRet.S

@[expose] public section

/-- **The call of `Segment::link`**, returning at `lkRet`: the call's edge, RDI the segment, ESI
`a2`'s 8 bytes (ghost 63), EDX `a3` (ghost 56). -/
def CallLeaf (lf : Leaf) : Prop :=
  lf.stop = .call linkLabel lkRet.i ∧
    callOk2 [] [] [] lkEnt lkRet 2 lf.S limCall climSeg [] = true ∧
    writesWithin lf.S limCall = true ∧
    (lkEnt.dirty ++ limCall ++ climSeg).all (covered [] [] lkEnt lkRet) = true ∧
    lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
    lf.S.reg .rsi = some (.var 63) ∧ lf.S.reg .rdx = some (.var 56)

/-- **After `link`**: to the bumps' entry, nothing written. -/
def RetLeaf (lf : Leaf) : Prop :=
  lf.stop = .at lkExit.i ∧ edgeOk2 [] lkRet lkExit 2 lf.S [] = true ∧
    lkRet.dirty.all (covered [] [] lkRet lkExit) = true

end

public section

theorem ok_E : callOk2 [] [] [] lkEnt lkRet 2 wE.S0 limCall climSeg [] = true ∧
    writesWithin wE.S0 limCall = true ∧
    (lkEnt.dirty ++ limCall ++ climSeg).all (covered [] [] lkEnt lkRet) = true ∧
    wE.S0.reg .rsp = some (.ptr 0 0) ∧ wE.S0.reg .rdi = some (.ptr 1 0) ∧
    wE.S0.reg .rsi = some (.var 63) ∧ wE.S0.reg .rdx = some (.var 56) := by decide +kernel

theorem ok_R : edgeOk2 [] lkRet lkExit 2 wR.S0 [] = true ∧
    lkRet.dirty.all (covered [] [] lkRet lkExit) = true := by decide +kernel

/-- **The walk to `link`.** -/
theorem walkE : WalkOf jt lkEnt CallLeaf := .of wE ⟨⟨rfl, ok_E⟩, trivial⟩

/-- **The walk after `link`.** -/
theorem walkR : WalkOf jt lkRet RetLeaf := .of wR ⟨⟨rfl, ok_R⟩, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Lk
