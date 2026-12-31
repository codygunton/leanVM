module

public import ProverAsm.P03.Text
public import ProverAsm.P02CertSrc.P02Fixed
import ProverAsm.Heavy

/-!
# `P03Fixed`: a process at an entry has loaded the program of `P02Fixed`

**One fact here has no proof: `Shows`, that the process was as the recording says** (`Record.lean`). A program stopped the process and read it; Lean sees only what the program wrote. All else is proved from the recording and the file.

`P03Fixed` is `P03C` (`Text.lean`) with `P02Fixed` in the place of the clause of P.02, on one layout and one pair of call sites.

**What it does not say.** It speaks of one moment, the first instruction of the entry: nothing of the return, which the text fixed first had. It does not say that the process's run is the model's run, nor that the installed C library meets its contracts.

**Example.** For the linked test file and one recorded process: `Deployment.P03.Target.p03_holds`, in the generated module `ProverAsm/P03Rec/Recording.lean`, under `Shows`. No Lean term is a process with `Shows`.
-/

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.P02CertSrc (P02Fixed)

@[expose] public section

/-- The entry of `P03C` for one of `P02Fixed`. -/
def entryOf : P02CertSrc.Frozen.Entry → Entry
  | .prove => .prove
  | .execute => .execute

/-- **The process `run` has loaded the file `bs` of `P02Fixed` and is at the first instruction of the entry `e`**, called from the site that `P02Fixed` has for it. `k` bytes of the thread's block are below the thread pointer; the file ends below `top`. -/
structure P03Fixed (bs : ByteArray) (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (k top : Nat) (calls : P02CertSrc.Frozen.Entry → P02CertSrc.Frozen.CallSite)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) (e : P02CertSrc.Frozen.Entry) (run : EntryRun) : Prop where
  file : P02Fixed bs fs ts Xs k top calls hX
  /-- For each model library `lib` that the layout has room for. -/
  process : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ lib (hL : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true),
    P03C (entryOf e) f fs ts Xs lib hL run (calls e).pc k k top

end

end ProverAsm.P03
