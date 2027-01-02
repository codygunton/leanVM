module

public import ProverEnd.Guest.PublicationPinned
public import ProverX64V3Clmul.Runtime.LibraryContracts
import ProverAsm.Heavy

/-!
# P.08's words for the pinned guest, from the contracts of the C library (x86-64)

**`guest_publication_library`**: `guest_publication_reaches` with `LibraryContracts` in the place of `ProveLibraryDf`, so the setups of `TOPOLOGY` and `POOL` are proved.
`LibraryContracts.lean` lists what stays open.
-/

namespace ProverEnd.Guest

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Shim
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {Lc : LibraryShape b.rt} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **P.08's words for this fork's pinned guest**, from the C library's contracts, with the serial run's page count at 23, 69 and 118. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem guest_publication_library
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + ExecOnce.frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (hrule : CallRule m) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) {y : WalkState GPow} {es : List Emit} (hcomp : Completed x program y es)
    -- The program is this fork's pinned guest, with its hint table, and `ReachesCall` is proved.
    (hprog : x.prog = LeanVM.Guest.guestProgram) (hhints : x.adv.hints = LeanVM.Guest.Data.adviceHints) :
    Eventually (step1 Host.exe) (fun out ↦ ColdStop out ∨ ∃ ebl kbl, PublishedWords kp b.rt σ x bl m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl out ∧
        ((publishedRun program y es).unconstrainedReads = [] → Eventually (step1 Host.exe) (fun layout ↦ ∃ σL,
          LayoutWords ke (execStack b) b.rt σ x program m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl σL layout ∧
          Eventually (step1 Host.exe) (fun next ↦ BuildWords ke (execStack b) b.rt σ tb off x program bl m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl σL layout next ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc layout.data next.data) ∨ AtStop next) layout) out))
      ⟨m, Kraken.label! cpuProveLabel⟩ :=
  publication_exact_plain hf hl hm hke hkp L E (C.prove hl hS) hge h1 h2 h3 hv hρ hrule A hap hld hcomp fun h ↦ guest_grows reachesCall hv A.made hprog hhints h

end

end ProverEnd.Guest

#guard_axioms ProverEnd.Guest.guest_publication_library
