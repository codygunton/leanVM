module

public import ProverAsm.Model.End.InputSums
public import ProverX64V3Clmul.Execute.ExecOnce.CallReads
public import ProverX64V3Clmul.Execute.WalkMem.SitesShort
import ProverAsm.Heavy

/-!
# What the entry says of the number of the bytes read (x86-64)

`EntryTight c cp wit`: the functions and the lines of the program of the call `c` have few bytes, and the sums of its lists' sizes are small. A valid input gives both (`EntryTight.of_sums`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverAsm.Model.End (InputSums armLen)
open ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Parameters (E)

/-- **The program `cp` of the call `c` has few bytes of names and lines, and its lists and the witness `wit` have few bytes.** -/
public structure EntryTight [WalkMem.SitesLaw] (c : Call) (cp : Compiled) (wit : List (String × List (List E))) : Prop where
  bare : SitesLaw.At c.m0.dmem c.prog
  size : cp.prog.size < 2 ^ 30
  lists : cp.hints.length < 2 ^ 32
  hints : (cp.hints.map (·.2.length)).sum ≤ 2 ^ 32
  arms : (cp.hints.map fun e ↦ (e.2.map armLen).sum).sum ≤ 2 ^ 32
  names : ((planNew cp wit).2.toList.map (·.utf8ByteSize)).sum ≤ 2 ^ 32
  entries : (wit.map (·.2.length)).sum ≤ 2 ^ 32
  values : (wit.map fun w ↦ (w.2.map List.length).sum).sum ≤ 2 ^ 32

/-- **For `start`'s program.** -/
public theorem EntryTight.of_sums [WalkMem.SitesLaw] {c : Call} {program : ProverAsm.Model.Shim.Program} (hb : SitesLaw.At c.m0.dmem c.prog) (h : InputSums program) :
    EntryTight c (program.decoded.compiled program.decoded.hints) program.decoded.witness :=
  ⟨hb, h.size, h.lists, h.hints, h.arms, h.names, h.entries, h.values⟩

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.EntryTight.of_sums
