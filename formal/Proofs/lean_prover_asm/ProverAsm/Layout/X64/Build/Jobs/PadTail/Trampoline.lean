module

public import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Exec
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Pool.FillEq.Head
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverX64V3Clmul.Runtime.Common

/-!
# The pad tail's job: its values and the facts of a run (x86-64)

- `zero`: the values that the job writes.
- `Ctx`: what a run of the trampoline knows throughout: its stack, the job's bytes apart from it, and the job's
  invariant at the entry.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.PadTail

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Witness.SplitStackClosure3Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS ofNat_wordOf Saves reg_of_keepsAll symByteOf_eq
  wordAt_of_bytesAt ult_ofNat mapped24)
open ProverX64V3Clmul.Calib (stackBelow_toNat frame_noWrap frameEnv frame_rsp load_ret)
open ProverAsm.Runtime (WordAt scratch scratchRet Claim ClaimRunIn CallGot RunStepIn EnvIn exec_atIn roIn rwIn GotApart)
open ProverAsm.Contract.Layout (wordsTask wordsEff PadTailInv PadTailJ padTailJob padTailReads InWordsOf colOff
  wordsByte get?_wordsLoop_of get?_wordsLoop_not get?_wordsEff_not InWordsOf.inRange getD_mem wordsW)
open ProverAsm.Model.Witness.Columns (fillChunk)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open scoped Classical

@[expose] public section

/-- The pad tail's values: every word `0`. -/
abbrev zero : Nat → Nat → BitVec 64 := fun _ _ ↦ 0

/-- What a run of the trampoline from `m` knows throughout: the stack, the job's bytes apart from it, the job's
invariant at the entry, and `d1`, the memory after the prologue, `m`'s but for the pushes. -/
structure Ctx [Kraken.Labels] (S S' : Nat) (m : MachineData) (data e v base : BitVec 64) (n : Nat) (d1 : DataMem) :
    Prop where
  hS : S' + 48 ≤ S
  st : StackOk m S
  hJ : ∀ p, scratchRet m S p → ¬ PadTailJ data e v base n p
  inv : PadTailInv data e v base n m.dmem
  so1 : SameOutside m.dmem d1 (InRange (stackBelow m 40) 40)
  k1 : Kept m.dmem d1

end

public section

/-! ## Addresses -/

namespace Ctx

variable [Kraken.Labels] {S S' n : Nat} {m : MachineData} {data e v base : BitVec 64} {d1 : DataMem}
  (C : Ctx S S' m data e v base n d1)

include C

end Ctx

variable [h : Host] {k : Nat} {rt : ProverAsm.Runtime.Runtime} {Rd Wr : BitVec 64 → Prop}

/-! ## The prologue -/

/-! ## A task -/

/-! ## The loop -/

/-! ## The epilogue -/

/-! ## A claim -/

end

end ProverAsm.Layout.X64.Build.Jobs.PadTail
