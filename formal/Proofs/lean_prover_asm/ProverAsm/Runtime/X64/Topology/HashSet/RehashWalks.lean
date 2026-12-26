module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Std.MakeHasherClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Std.MakeHasherClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `reserve_rehash`: the walks

Region `0` is the frame, 128 bytes below the entry's RSP and the return address. A walk's other regions are only the
ranges it needs: the table's header, a GOT slot, a group of control bytes, a bucket. Their addresses are the terms the
code computes (`al`), and an aligned load gives the fact that its group is aligned (`bd`).

The cuts: `33` the new size, `77` the block's size, `94` the overflow's panic, `42` the rehash in place, which is dead
here; `124` the loop's start, `133` its head, `137` the next group, `144` the next full bucket, `147` its hash; `200`
the probe's next group, `163` and `167` the slot, `209` the slot of a small table, `170` and `178` the copy; `386` the
end; `402` the stop of a failed allocation. The others are the calls' returns.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Std.MakeHasherClosure0

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [33, 42, 77, 94, 124, 133, 137, 144, 147, 163, 167, 170, 178, 200, 209, 386, 402]

/-- A state in the body, with the written ranges `ws` and the read ones `rs`. -/
def cutS (ws rs : List Nat) (regs : List (Reg64 × Sym) := []) (labs : List (Label × Nat) := [])
    (kn : List Write := []) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : SState :=
  wst (136 :: (ws ++ rs)) (List.range' (ws.length + 1) rs.length) ((.rsp, .ptr 0 8) :: regs) labs kn al bd

/-- The entry's state. -/
def cutE : SState := wst [136, 32] [] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]

/-- Region `r` is aligned to 16 bytes. -/
def al16 (r : Nat) : Sym × Nat := (.bin .and .W64 (.ptr r 0) (.lit 15), 1)

/-- `x + y`. -/
def addS (x y : Sym) : Sym := .bin .add .W64 x y

/-- `24 x`, as the copy computes it. -/
def x24 (r : Reg64) : Sym :=
  addS (.bin .shl .W64 (.reg r) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.reg r) (.lit 3)) (.lit 2))

/-- `-24 r13`, as the hash's arguments' loads compute it. -/
def neg24 : Sym :=
  .bin .mul .W64 (addS (.un .neg .W64 (.reg .r13)) (.bin .mul .W64 (.un .neg .W64 (.reg .r13)) (.lit 2))) (.lit 8)

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 cutE
sym_walk w33 := run code jumpTargets cuts 33 (cutS [] [])
sym_walk w77 := run code jumpTargets cuts 77
  (cutS [] [8] [] [(gotLabel "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk w94 := run code jumpTargets cuts 94 (cutS [] [])
sym_walk w402 := run code jumpTargets cuts 402 (cutS [] [])
sym_walk w102 := run code jumpTargets cuts 102
  (cutS [] [8] [] [(gotLabel "memset", 1)] [⟨1, 0, 8, .label "memset"⟩])
sym_walk w119 := run code jumpTargets cuts 119 (cutS [32] [] [(.r15, .ptr 1 0)])
sym_walk w124 := run code jumpTargets cuts 124 (cutS [32] [16] [(.r15, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)] [al16 2])
sym_walk w133 := run code jumpTargets cuts 133 (cutS [] [])
sym_walk w137 := run code jumpTargets cuts 137 (cutS [] [16] [] [] [] [(.reg .rbp, 1, -16)] [al16 1])
sym_walk w144 := run code jumpTargets cuts 144 (cutS [] [])
sym_walk w147 := run code jumpTargets cuts 147 (cutS [] [24] [] [] [] [(addS (.reg .rdi) neg24, 1, 24)])
sym_walk w155 := run code jumpTargets cuts 155
  (cutS [] [16] [] [] [] [(addS (.reg .r12) (.bin .and .W64 (.reg .rax) (.load 0 40 8)), 1, 0)])
sym_walk w200 := run code jumpTargets cuts 200
  (cutS [] [16] [] [] [] [(addS (.reg .r12) (.bin .and .W64 (addS (.reg .rsi) (.reg .rcx)) (.reg .r8)), 1, 0)])
sym_walk w163 := run code jumpTargets cuts 163 (cutS [] [])
sym_walk w167 := run code jumpTargets cuts 167 (cutS [] [1] [] [] [] [(addS (.reg .r12) (.reg .rdx), 1, 0)])
sym_walk w209 := run code jumpTargets cuts 209 (cutS [] [16] [] [] [] [(.reg .r12, 1, 0)] [al16 1])
sym_walk w170 := run code jumpTargets cuts 170 (cutS [1] [] [] [] [] [(addS (.reg .r12) (.reg .rdx), 1, 0)])
sym_walk w178 := run code jumpTargets cuts 178 (cutS [1, 24] [24] [] [] []
  [(addS (.reg .r12) (.reg .rsi), 1, -16), (.bin .sub .W64 (.reg .rdi) (x24 .r13), 3, 24),
    (.bin .sub .W64 (.reg .r12) (x24 .rdx), 2, 24), (addS (.reg .r12) (.un .neg .W64 (x24 .rdx)), 2, 24)])
sym_walk w386 := run code jumpTargets cuts 386
  (cutS [32] [8] [(.r15, .ptr 1 0)] [(gotLabel "free", 2)] [⟨2, 0, 8, .label "free"⟩])
sym_walk w401 := run code jumpTargets cuts 401 (cutS [] [])

end ProverAsm.Runtime.Topo.HashSet.Rehash
