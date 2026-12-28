module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The names' `reserve_rehash`, x86v3clmul: the walks

`RawTable<(&str, u32)>::reserve_rehash` on the resize that `RehashPre` leaves live: the rehash in place (`163`) and the
overflow's panic (`398`) are cuts that no walk leaves. Region `0` is the frame, 128 bytes below the entry's RSP and the return
address. A walk's other regions are only the ranges that it needs, at the addresses that the code computes (`al`); an aligned load
gives the fact that its group is aligned (`bd`).

The cuts: `34` after `fallible_with_capacity`; `45` the old table's first group, `53` the group's next full bucket, `57` the next
group, `64` the bucket and `70` its entry; `88` two bytes of its key, `104` the last byte; `117` the new table's first group, `152` the next one,
`125` the slot, `159` the slot of a small table; `133` and `134` the slot's control byte and its mirror, `140` the entry's copy;
`177` the header, `195` after `free`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst al16 addS)
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [34, 45, 53, 57, 64, 70, 88, 104, 117, 125, 133, 134, 140, 152, 159, 163, 177, 195, 398]

/-- A state in the body, with the written ranges `ws` and the read ones `rs`. -/
def cutS (ws rs : List Nat) (regs : List (Reg64 × Sym) := []) (labs : List (Label × Nat) := [])
    (kn : List Write := []) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : SState :=
  wst (136 :: (ws ++ rs)) (List.range' (ws.length + 1) rs.length) ((.rsp, .ptr 0 8) :: regs) labs kn al bd

/-- The entry's state: the header is only read. -/
def cutE : SState := wst [136, 32] [1] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]

/-- `x + 8 y`. -/
def idx8 (x y : Reg64) : Sym := addS (.reg x) (.bin .mul .W64 (.reg y) (.lit 8))

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 cutE
sym_walk w34 := run code jumpTargets cuts 34 (cutS [] [32] [(.r12, .ptr 1 0)])
sym_walk w45 := run code jumpTargets cuts 45 (cutS [] [16] [] [] [] [(.reg .rdi, 1, 0)] [al16 1])
sym_walk w53 := run code jumpTargets cuts 53 (cutS [] [])
sym_walk w57 := run code jumpTargets cuts 57 (cutS [] [16] [] [] [] [(.reg .r11, 1, -16)] [al16 1])
sym_walk w64 := run code jumpTargets cuts 64 (cutS [] [])
sym_walk w70 := run code jumpTargets cuts 70 (cutS [] [24] [] [] [] [(idx8 .rdi .rcx, 1, 24)])
sym_walk w88 := run code jumpTargets cuts 88 (cutS [] [2] [] [] [] [(.reg .r8, 1, 0)])
sym_walk w104 := run code jumpTargets cuts 104 (cutS [] [1] [] [] [] [(.reg .r8, 1, 0)])
sym_walk w117 := run code jumpTargets cuts 117 (cutS [] [16] [] [] [] [(addS (.reg .rsi) (.reg .rdx), 1, 0)])
sym_walk w152 := run code jumpTargets cuts 152 (cutS [] [16] [] [] [] [(addS (.reg .rsi) (.reg .rdx), 1, 0)])
sym_walk w125 := run code jumpTargets cuts 125 (cutS [] [1] [] [] [] [(addS (.reg .rsi) (.reg .r8), 1, 0)])
sym_walk w159 := run code jumpTargets cuts 159 (cutS [] [16] [] [] [] [(.reg .rsi, 1, 0)] [al16 1])
sym_walk w133 := run code jumpTargets cuts 133 (cutS [1] [] [] [] [] [(addS (.reg .rsi) (.reg .r8), 1, 0)])
sym_walk w134 := run code jumpTargets cuts 134 (cutS [1] [] [] [] [] [(addS (.reg .rsi) (.reg .rdx), 1, -16)])
sym_walk w140 := run code jumpTargets cuts 140 (cutS [24] [24] [] [] [] [(idx8 .rdi .rcx, 2, 0), (idx8 .rsi .rdx, 1, 0)])
sym_walk w177 := run code jumpTargets cuts 177
  (cutS [32] [8] [] [(gotLabel "free", 2)] [⟨2, 0, 8, .label "free"⟩] [(.load 0 40 8, 1, 0)])
sym_walk w195 := run code jumpTargets cuts 195 (cutS [] [])

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
