module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToStringInner
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToStringInner
public import ProverAsm.Runtime.X64.Hrk.Contract
public meta import ProverAsm.Runtime.X64.Hrk.Contract
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `fs::read_to_string`: the walks between calls

Regions: `0` the frame, 560 bytes below the entry's RSP and the return address; `1` the result; then a GOT slot, or
`OS_FUNCTIONS` and `errno`, or `OS_FUNCTIONS` and std's table of its functions.

In the frame: `8` the path's copy (384 bytes), and later each callee's result; `400` the closure of `File::open`, `408`
the options; `432` to `464` spills (`456` the result's address); `472` the size of the next read; `484` the descriptor;
`488` the result of the open call, then the `Vec` that is read into: its capacity, address (`496`) and length (`504`).

`ReadScan.lean` has the search in the path's copy (`22` to `91` or `112`).
-/

namespace ProverAsm.Runtime.Topo.Inner.ReadFs

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Runtime.ReadToStringInner

@[expose] public section

/-- The body's registers. -/
abbrev B0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 552)]

/-- The same, while R13 holds the result's address. -/
abbrev B1 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 552), (.r13, .ptr 1 0)]

/-- A walk with the frame and the result. -/
abbrev w1 (regs : List (Reg64 × Sym)) : SState := wst [568, 24] [] regs

/-- A walk with a GOT slot. -/
abbrev wS (l : Label) (regs : List (Reg64 × Sym)) : SState :=
  wst [568, 24, 8] [2] regs [(gotLabel l, 2)] [⟨2, 0, 8, .label l⟩]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [16] 0 (w1 [(.rsp, .ptr 0 560), (.rdi, .ptr 1 0)])
sym_walk w16 := run code jumpTargets [18, 458] 16 (w1 B0)
sym_walk w18 := run code jumpTargets [] 18 (wS "memcpy" B0)
sym_walk w91 := run code jumpTargets [] 91 (w1 B0)
sym_walk w95 := run code jumpTargets [97, 118] 95 (w1 B0)
sym_walk w458 := run code jumpTargets [] 458 (w1 B0)
sym_walk w463 := run code jumpTargets [97, 118] 463 (w1 B0)
sym_walk w112 := run code jumpTargets [118] 112 (w1 B0)
sym_walk w118 := run code jumpTargets [449] 118 (w1 B1)
sym_walk w97 := run code jumpTargets [] 97 (w1 B0)
sym_walk w104 := run code jumpTargets [123, 140, 192] 104 (w1 B0)
sym_walk w123 := run code jumpTargets [] 123 (wS "fstat64" B0)
sym_walk w134 := run code jumpTargets [140] 134 (wS "__errno_location" B0)
sym_walk w174 := run code jumpTargets [179, 472] 174
  (wst [568, 24, 8, 4] [2, 3] B0 [(hrkOsFunctions, 2)] [] [(.reg .rax, 3, 0)])
sym_walk w472 := run code jumpTargets [179] 472 (wst [568, 24, 8] [] B0 [(hrkOsFunctions, 2)])
sym_walk w179 := run code jumpTargets [192] 179 (w1 B0)
sym_walk w192 := run code jumpTargets [200] 192 (w1 B0)
sym_walk w140 := run code jumpTargets [147, 385] 140 (w1 B0)
sym_walk w385 := run code jumpTargets [] 385 (w1 B0)
sym_walk w391 := run code jumpTargets [147, 437, 446] 391 (w1 B1)
sym_walk w147 := run code jumpTargets [165, 200] 147 (w1 B0)
sym_walk w165 := run code jumpTargets [216] 165 (w1 B0)
sym_walk w200 := run code jumpTargets [] 200 (w1 B0)
sym_walk w204 := run code jumpTargets [216, 412] 204 (w1 B0)
sym_walk w216 := run code jumpTargets [226, 245] 216 (w1 B0)
sym_walk w226 := run code jumpTargets [] 226 (w1 B0)
sym_walk w230 := run code jumpTargets [226, 245, 412] 230 (w1 B0)
sym_walk w245 := run code jumpTargets [274, 410] 245 (w1 B0)
sym_walk w263 := run code jumpTargets [265, 410] 263 (w1 B0)
sym_walk w265 := run code jumpTargets [290] 265 (w1 B0)
sym_walk w274 := run code jumpTargets [290, 296, 466] 274 (w1 B0)
sym_walk w466 := run code jumpTargets [] 466 (w1 B0)
sym_walk w290 := run code jumpTargets [296] 290 (w1 B0)
sym_walk w296 := run code jumpTargets [304] 296 (w1 B0)
sym_walk w304 := run code jumpTargets [] 304 (wS "read" B0)
sym_walk w310 := run code jumpTargets [329] 310 (wS "__errno_location" B0)
sym_walk w313 := run code jumpTargets [318, 325] 313
  (wst [568, 24, 8, 4] [2, 3] B0 [(hrkOsFunctions, 2)] [] [(.reg .rax, 3, 0)])
sym_walk w325 := run code jumpTargets [318] 325 (wst [568, 24, 8] [] B0 [(hrkOsFunctions, 2)])
sym_walk w318 := run code jumpTargets [] 318 (wst [568, 24, 8, 24] [2, 3] B0 [(hrkOsFunctions, 2), (hrkOsTable, 3)]
  [⟨2, 0, 8, .label hrkOsTable⟩, ⟨3, 16, 8, .label hrkIsInterrupted⟩])
sym_walk w322 := run code jumpTargets [304, 364] 322 (w1 B0)
sym_walk w364 := run code jumpTargets [412] 364 (w1 B0)
sym_walk w329 := run code jumpTargets [346, 356, 412] 329 (w1 B0)
sym_walk w346 := run code jumpTargets [216, 349] 346 (w1 B0)
sym_walk w349 := run code jumpTargets [216] 349 (w1 B0)
sym_walk w356 := run code jumpTargets [216] 356 (w1 B0)
sym_walk w410 := run code jumpTargets [412] 410 (w1 B0)
sym_walk w412 := run code jumpTargets [] 412 (w1 B0)
sym_walk w418 := run code jumpTargets [446] 418 (wS "free" B1)
sym_walk w440 := run code jumpTargets [446] 440 (w1 B0)
sym_walk w446 := run code jumpTargets [] 446 (wS "close" B0)
sym_walk w449 := run code jumpTargets [] 449 (w1 B0)

end ProverAsm.Runtime.Topo.Inner.ReadFs
