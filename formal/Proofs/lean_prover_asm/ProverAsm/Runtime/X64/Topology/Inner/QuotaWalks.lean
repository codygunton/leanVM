module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `quota_v1`'s closure: the walks between calls

Regions: `0` the frame, 496 bytes below the entry's RSP and the return address; `1` the path's header, `2` the line's;
then a GOT slot, or the byte that the code reads. In the frame: `16` the path's copy (384 bytes), `400` the closure of
`File::open` (the address of the options), `408` the options, `432` the result of the open call.

`QuotaScan.lean` has the search in the path's copy (`73` to `149` or `160`), `QuotaNum.lean` the number (`227` to
`211`).
-/

namespace ProverAsm.Runtime.Topo.Inner.Quota

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Runtime.CgroupQuotaV1

@[expose] public section

/-- The body's registers. -/
abbrev B : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 488), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)]

/-- A walk with the frame and the headers. -/
abbrev w2 (regs : List (Reg64 × Sym)) : SState := wst [504, 24, 24] [] regs

/-- A walk with a GOT slot. -/
abbrev wS (l : Label) (regs : List (Reg64 × Sym)) : SState :=
  wst [504, 24, 24, 8] [3] regs [(gotLabel l, 3)] [⟨3, 0, 8, .label l⟩]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [16, 44] 0 (wst [504, 24, 24, 1] [3]
  [(.rsp, .ptr 0 496), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [] [] [(.reg .rdx, 3, 0)])
sym_walk w16 := run code jumpTargets [18, 46] 16 (w2 B)
sym_walk w44 := run code jumpTargets [32, 46, 51] 44 (w2 B)
sym_walk w18 := run code jumpTargets [24, 28] 18 (wst [504, 24, 24, 1] [3] B [] []
  [(.bin .add .W64 (.load 1 8 8) (.reg .r12), 3, 1)])
sym_walk w327 := run code jumpTargets [24] 327 (w2 B)
sym_walk w24 := run code jumpTargets [28] 24 (wst [504, 24, 24, 1] [] B [] []
  [(.bin .add .W64 (.reg .rcx) (.reg .r12), 3, 0)])
sym_walk w28 := run code jumpTargets [32, 51] 28 (w2 B)
sym_walk w32 := run code jumpTargets [] 32 (w2 B)
sym_walk w40 := run code jumpTargets [51] 40 (w2 B)
sym_walk w51 := run code jumpTargets [] 51 (wS "memcpy" B)
sym_walk w57 := run code jumpTargets [67] 57 (w2 B)
sym_walk w67 := run code jumpTargets [69, 311] 67 (w2 B)
sym_walk w69 := run code jumpTargets [] 69 (wS "memcpy" B)
sym_walk w311 := run code jumpTargets [] 311 (w2 B)
sym_walk w316 := run code jumpTargets [155, 166] 316 (w2 B)
sym_walk w149 := run code jumpTargets [] 149 (w2 B)
sym_walk w153 := run code jumpTargets [155, 166] 153 (w2 B)
sym_walk w160 := run code jumpTargets [166] 160 (w2 B)
sym_walk w155 := run code jumpTargets [] 155 (w2 B)
sym_walk w166 := run code jumpTargets [] 166 (w2 B)
sym_walk w174 := run code jumpTargets [187] 174 (w2 B)
sym_walk w187 := run code jumpTargets [208] 187 (w2 B)
sym_walk w194 := run code jumpTargets [221] 194 (wS "close" B)
sym_walk w208 := run code jumpTargets [] 208 (w2 B)
sym_walk w221 := run code jumpTargets [] 221 (wS "close" B)
sym_walk w224 := run code jumpTargets [] 224 (w2 B)
sym_walk w211 := run code jumpTargets [] 211 (w2 B)

end ProverAsm.Runtime.Topo.Inner.Quota
