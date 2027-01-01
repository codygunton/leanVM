module

public import ProverAsm.P02CertSrc.P02Fixed

/-!
# P.02: the linked image, as the target

`Deployment.P02.Target.p02` is the text of the row P.02 (Wave 0, "Linked image"): the frozen `P02` of the held tree (`Frozen.P02`, `FrozenP02.lean`) with the old checker's search and test replaced by our file check, as `P02Fixed`.
The theorem is generated from the linked test file: `Deployment.P02.Target.p02_holds` is in the certificate library (`ProverAsm.P02Cert.Fixed`; `scripts/p02cert/build.sh` generates and builds it), because it needs the file.
-/

namespace Deployment.P02.Target

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.P02CertSrc
open ProverAsm.P02CertSrc.Frozen (Entry CallSite)

@[expose] public section

/-- P.02. Date: 31 December 2026; approved by the project's coordinator. The row's text was frozen as `Frozen.P02`; this is the text that replaces it.

**What it says**, for the bytes `bs` of the linked file, its layout (`fs` the functions, `ts` the tables, `Xs` the other sections) and the two sites `calls` that call the entries: the file passes main's file check
(`file`: parse, sections, names bound to the file's own symbols, the code and the tables byte for byte, targets and statics, coverage, places apart), and in the host that the layout gives: each pinned function is `Placed` at its address with each instruction's size; the relocated tables and statics are placed, apart and in reach;
the thread-local layout and `SCRATCH`'s offset are the file's; the two alignments the executor needs hold; no writable segment aliases a function or a table; each label of the layout is resolved; the pinned thread-local accesses have the linker's 12 bytes; the two entries are called at two places.

**What the old checker's search is replaced by.** The frozen text has `checkLinkedElfX64` find the layout, then `verifyX64Elf`, `x64ExtEdgesOk`, `x64GotEvidenceOk`. Here the layout is given and `file` is checked against the bytes. **Weaker:** nothing says a program finds this layout by itself.
**Stronger:** each label of the layout is resolved, not only those of the old checker's table, and the names are bound to the one symbol of that name in the file.

**Symbol versions** (`.gnu.version`) are looked at neither by the old checker nor by `file`.

**At 67 places the file does not have the pinned instructions.** There the pinned code has two instructions, `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`, and the linker put one instruction of its own in their 12 bytes, a read of `%fs:0` into RAX.
The check accepts exactly these 12 bytes there, by a rule (`CodeAt.pair`): it does not decode them. The model's host has the pinned pair, so `Placed` speaks of the pair there, not of the bytes that run.
This text does not say that both do the same. `TlsPair.relaxed_refines` says it for one pair, under premises on the C library and on the processor; P.03 has it for each of the 67 (`Deployment.P03.Target.p03`).

**It speaks of the pinned test file only.** `p02_holds` is for `wave0.elf` (sha256 fixed in the generator); that this is the file that ships, and that a run loads these bytes, is a premise of the theorem, not said here.
No field speaks of a call, a stack, a thread pointer or a process. -/
def p02 (bs : ByteArray) (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (k top : Nat) (calls : Entry → CallSite)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) : Prop :=
  P02Fixed bs fs ts Xs k top calls hX

end

end Deployment.P02.Target
