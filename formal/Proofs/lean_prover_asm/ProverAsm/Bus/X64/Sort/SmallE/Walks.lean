module

public import ProverAsm.Bus.X64.Sort.SmallE.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.SmallE.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure03

/-!
# `small_sort_general<(usize, F192)>`'s walks

Each cut's walk (`sym_walk`), its leaves in order:
- `wEntry`: the return (`n < 2`), `s2`, `s8`;
- `wS8`: `q1`; `wQ1`: `q2`;
- `wQ2`, `wS2`: `mg`, `ra`, `la`;
- `wLa`: `mg`, `ra`, `la`, `lz`, `lb`; `wLb`: `lz`, `lb`, `mg`, `ra`, `la`; `wLz`: `mg`, `ra`, `la`;
- `wRa`: `mg`, `ra`, `rz`, `rb`; `wRb`: `rz`, `rb`, `mg`, `ra`; `wRz`: `mg`, `ra`;
- `wMg`: `od` and `mg`, for each of the four ways the two comparisons go;
- `wOd`: for an odd `n` the panic, the return, the return, the panic; for an even `n` the return, the panic, the
  panic, the return; as the ends meet.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wS8 := run code (jumpTable code) cuts s8.i s8.S

sym_walk wQ1 := run code (jumpTable code) cuts q1.i q1.S

sym_walk wQ2 := run code (jumpTable code) cuts q2.i q2.S

sym_walk wS2 := run code (jumpTable code) cuts s2.i s2.S

sym_walk wLa := run code (jumpTable code) cuts la.i la.S

sym_walk wLb := run code (jumpTable code) cuts lb.i lb.S

sym_walk wLz := run code (jumpTable code) cuts lz.i lz.S

sym_walk wRa := run code (jumpTable code) cuts ra.i ra.S

sym_walk wRb := run code (jumpTable code) cuts rb.i rb.S

sym_walk wRz := run code (jumpTable code) cuts rz.i rz.S

sym_walk wMg := run code (jumpTable code) cuts mg.i mg.S

sym_walk wOd := run code (jumpTable code) cuts od.i od.S

end

end ProverAsm.Bus.X64.Sort.SmallE
