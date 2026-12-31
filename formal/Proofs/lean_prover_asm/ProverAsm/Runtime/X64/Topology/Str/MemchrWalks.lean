module

public import ProverAsm.Runtime.X64.Topology.Str.Kit
public meta import ProverAsm.Runtime.X64.Topology.Str.Kit
public import Bridge.ProverX64V3Clmul.Code.Runtime.MemchrAligned
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.MemchrAligned
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `memchr_aligned`: the walks

Regions, all read only: `0` the return address; `1` the 16-byte constant; `2` the bytes the walk reads. The cuts: `33`
the bytes before the first aligned one, `16` the pairs of words, `42` the rest, `53` its bytes, `63` a byte found.
-/

namespace ProverAsm.Runtime.Topo.Memchr

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Runtime.MemchrAligned

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [16, 33, 42, 53, 63]

/-- A state whose third region, `w` bytes (none if `0`), is at `RSI + x`. -/
def cut (w : Nat) (x : Reg64) : SState :=
  roCut ([8, 16] ++ if w = 0 then [] else [w]) [(.rsp, .ptr 0 0)] [(memchrPool, 1)] [alignFact 1 16]
    (if w = 0 then [] else [(.bin .add .W64 (.reg .rsi) (.reg x), 2, 0)])
    [(.mm0, mkLanes 8 (Sym.vreg .mm0)), (.mm1, mkLanes 8 (Sym.vreg .mm1))]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (cut 0 .rcx)
sym_walk w33 := run code jumpTargets cuts 33 (cut 1 .rcx)
sym_walk w16 := run code jumpTargets cuts 16 (cut 16 .r8)
sym_walk w42 := run code jumpTargets cuts 42 (cut 0 .rcx)
sym_walk w53 := run code jumpTargets cuts 53 (cut 1 .rcx)
sym_walk w63 := run code jumpTargets cuts 63 (cut 0 .rcx)

end ProverAsm.Runtime.Topo.Memchr
