module

public import ProverAsm.Runtime.X64.Eprint.Contract
public meta import ProverAsm.Runtime.X64.Eprint.Contract
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.StdioEprint
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `__eprint`: the walks

Regions: `0` the frame, 112 bytes below the entry's RSP and the return address; `1` `stderr`; `2` the thread's `ID`; `3` the counter of
the ids. RSP is at `8` in the frame, RBP at `104`.

- `wEntry`: from the entry to the call of `__tls_get_addr`;
- `wLock`: from its return to the call of `core::fmt::write`, with `stderr` free. `var 0` is the thread's id and `var 1` the counter;
- `wDone`, `wFail`: from the return of `core::fmt::write`, without an error and with the error `var 0`. Directive `65` is the
  panic for an error of the formatting alone, and `71` the test of an error that the formatting did not report.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.StdioEprint

set_option Elab.async false

@[expose] public section

/-- The four regions, with the words `kn` known, the registers `regs` and the aliases `al`. -/
def cut (al : List (Sym × Nat × Int)) (kn : List Write) : SState :=
  { init [120, 24, 8, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)] [(stderrLabel, 1), (counterLabel, 3)] [] al with known := kn }

/-- The entry. -/
def entryS : SState := init [120] [(.rsp, .ptr 0 112)]

/-- After `__tls_get_addr`: `stderr` is free. -/
def lockS : SState := cut [(.bin .add .W64 (.reg .rax) (.label idOffsetLabel), 2, 0)]
  [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩, ⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 4, .lit 0⟩, ⟨1, 12, 4, .lit 0⟩]

/-- After `core::fmt::write`, with the writer's error `v`: the thread has the lock. -/
def backS (v : Sym) : SState := cut [] [⟨0, 40, 8, v⟩, ⟨0, 64, 8, .ptr 1 0⟩, ⟨1, 8, 4, .lit 1⟩, ⟨1, 12, 4, .lit 1⟩]

sym_walk wEntry := run code jumpTargets [] 0 entryS
sym_walk wLock := run code jumpTargets [105] 15 lockS
sym_walk wDone := run code jumpTargets [65] 59 (backS (.lit 0))
sym_walk wFail := run code jumpTargets [65, 71] 59 (backS (.var 0))

end

end ProverAsm.Runtime.Eprint
