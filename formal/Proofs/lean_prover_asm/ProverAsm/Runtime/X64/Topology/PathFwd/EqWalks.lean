module

public import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public meta import ProverAsm.Runtime.X64.Topology.PathBack.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathComponentEq
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.PathComponentEq
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `<Component as PartialEq>::eq`: the walks

`eq(a, b)` (RDI, RSI) for components with the tags `6` to `9` (root, `.`, `..`, a name): the paths of a Unix host. The
comparison of prefixes (tags up to `5`), at directive `37`, is a cut that no run reaches. Regions: `0` the frame, 32
bytes below the entry's RSP and the return address; read only, `1` and `2` the first 24 bytes of the two components,
`3` the GOT slot of `bcmp`.
-/

namespace ProverAsm.Runtime.Topo.ComponentEq

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.Topo.PathBack (cutS)
open ProverX64V3Clmul.Runtime.PathComponentEq

set_option Elab.async false

@[expose] public section

/-- The entry. -/
def entryS : SState :=
  cutS [40, 24, 24, 8] [1, 2, 3] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]
    [(.label (gotLabel "bcmp"), 3, 0)] [⟨3, 0, 8, .label "bcmp"⟩]

/-- After `bcmp`. -/
def backS : SState := cutS [40] [] [(.rsp, .ptr 0 8)]

sym_walk wEntry := run code jumpTargets [37] 0 entryS
sym_walk wBack := run code jumpTargets [37] 29 backS

end

end ProverAsm.Runtime.Topo.ComponentEq
