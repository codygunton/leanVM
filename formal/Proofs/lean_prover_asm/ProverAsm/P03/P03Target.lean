module

public import ProverAsm.P03.Fixed

/-!
# P.03: the loaded process, as the target

**One fact of this row has no proof: `ProverAsm.P03.Shows`, that the process was as its recording says.** A program stopped the process and read it. The theorem has it as its premise.

`Deployment.P03.Target.p03` is the text of the row P.03 (Wave 0, "Loaded process"). The theorem `Deployment.P03.Target.p03_holds` is generated from the linked test file and one recording of a process
(`ProverAsm.P03Rec.Recording`; `scripts/p03record/build.sh` generates and builds it), because it needs both.
-/

namespace Deployment.P03.Target

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.P03
open ProverAsm.P02CertSrc.Frozen (CallSite)

@[expose] public section

/-- P.03. Date: 31 December 2026; approved by the project's coordinator.

**What it says.** The file `bs` is the program (`P02Fixed`), and the process `run`, stopped before the first instruction of the entry `e`, has loaded it: the code, the read-only tables and the relocated words are the file's at the load base and can not be written; the statics
and the calling thread's thread-locals have their first values; each import's slot has the address in the code of a library to which the import is bound; there is one thread; the call came from the site that `P02Fixed` has; nothing is mapped in the hole from `2 ^ 62` to `2 ^ 63`.

**Why the text fixed first is replaced.** It is false for this file: it asks that `.symtab` has 1,029 names that only the assembler knows, and it has the old checker.

**Weaker than that text:** nothing is said of the return and its status, nor of the code bytes at the return.

**What no recording can show**, and the text does not say: that the process's run is the model's run from the state of the model, and that the installed C library meets the contracts that the other rows assume.

**At 67 places the process does not have the pinned instructions.** The linker put its own 12 bytes, one read of `%fs:0` into RAX, in the place of the pinned pair `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`. The process has exactly these bytes there, and the model's host has the pair.
For each of the 67, what the code after the pair reaches from every state that the contract allows, it reaches both through the model's pair and after the linker's bytes (`TlsPair.relaxed_refines`). The premises are inside the clause:

- the contract of `__tls_get_addr` (`TlsGetAddrSpec`), that its stub jumps to it (`PltJmp`), and what the call asks of the state (`PairPre`);
- the word at the thread pointer is the thread pointer. The clause `thread` shows it at the entry, not later;
- `MovFs0`: what the processor does at the 12 bytes. This is our reading of the instruction. The model does not decode it, so no proof gives it.

**No theorem says that a whole run with these bytes is the model's run.** The clause is for one pair at a time.

**It speaks of one recorded call of `prove`** on one machine, with an empty environment and no address randomisation. -/
def p03 (bs : ByteArray) (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (k top : Nat) (calls : ProverAsm.P02CertSrc.Frozen.Entry → CallSite)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) (e : ProverAsm.P02CertSrc.Frozen.Entry) (run : EntryRun) : Prop :=
  P03Fixed bs fs ts Xs k top calls hX e run

end

end Deployment.P03.Target
