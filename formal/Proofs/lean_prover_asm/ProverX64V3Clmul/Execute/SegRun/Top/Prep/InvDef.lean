module

public import Elf.X64.Sym.Cfg.NoNew
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.CallDef

/-!
# Part of `Inv` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Inv`:
`call_safe`, `call_win`, `Fx`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- **What part (b) fixes at `Ready`**: the runtime and memory there, the call's blocks, `TABLE`;
`IN_TASK`'s address, the bounds' pointer, the `Mem`'s pages' pointer and count, the segments' count;
`Prediction::own`'s four `u32`; the g-power table and its blocks. -/
structure Fx where
  σ : RtState
  d : DataMem
  lv : List Region
  tb : Option GPowHdr
  it : BitVec 64
  bp : BitVec 64
  pt : BitVec 64
  pages : Nat
  segs : Nat
  ow : List Nat
  gh : GPowHdr
  t : GPow

end

public section

variable [Host] {c : Ctx} {r : Fx}

/-- **A safe byte across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_safe {σ1 σ2 : RtState} {m1 m2 : MachineData} (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {p : BitVec 64} (hs : Safe c σ1 m1.dmem p) (hG : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p :=
  hpost.2.2.2.1 p fun h ↦ by
    rcases h with h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp h))
    · exact hG h
    · exact isSome_isNone hs.1.2 h

/-- **A window of the frame across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_win {σ1 σ2 : RtState} {lv : List Region} {tb : Option GPowHdr}
    {m1 m2 : MachineData} (hso : Sofar c σ1 lv tb m1.dmem) (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {o n : Nat} (hon : o + n ≤ 2448) (hG : ∀ i < n, ¬ G (c.R + BitVec.ofNat 64 (o + i)))
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) n p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call_frame hso rfl hrsp hpost.2.2.2.1 (by omega) (hG i hi)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
