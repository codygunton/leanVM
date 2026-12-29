module

public import ProverAsm.Runtime.X64.Topology.HashSet.StateDef
public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.Elf.X64.Basic
public meta import ProverAsm.Runtime.X64.Topology.HashSet.StateDef

/-!
# `fallible_with_capacity`, x86v3clmul: the walks

`hashbrown`'s `RawTableInner::fallible_with_capacity::<Global>` (`Std.AllocGlobal`). Region `0` is the frame, 64 bytes below the
entry's RSP and the return address. The cuts: `34` the bucket count is in R13; `51` the capacity overflow's panic, `67` a layout of 0
bytes and `70` one below 16 bytes, which are dead here; `64` after `malloc`, `109` its failure; `97` after `memset`.
-/

namespace ProverX64V3Clmul.Execute.CapFn

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Std.AllocGlobal

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [34, 51, 64, 67, 70, 97, 109]

/-- A state in the body, with the written ranges `ws` and the read ones `rs`. -/
def cutS (ws rs : List Nat) (regs : List (Reg64 × Sym) := []) (labs : List (Label × Nat) := [])
    (kn : List Write := []) (al : List (Sym × Nat × Int) := []) : SState :=
  wst (72 :: (ws ++ rs)) (List.range' (ws.length + 1) rs.length) ((.rsp, .ptr 0 8) :: regs) labs kn al

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 (wst [72] [] [(.rsp, .ptr 0 64)])
sym_walk w34 := run code jumpTargets cuts 34 (cutS [] [8] [] [(gotLabel "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk w64 := run code jumpTargets cuts 64 (cutS [] [8] [] [(gotLabel "memset", 1)] [⟨1, 0, 8, .label "memset"⟩])
sym_walk w97 := run code jumpTargets cuts 97 (cutS [32] [] [(.rbx, .ptr 1 0)])
sym_walk w109 := run code jumpTargets cuts 109 (cutS [] [])

end ProverX64V3Clmul.Execute.CapFn
