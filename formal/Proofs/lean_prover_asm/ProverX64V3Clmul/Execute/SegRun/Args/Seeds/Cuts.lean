module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0

/-!
# The seeds' `reserve_rehash`, x86v3clmul: its cuts

`RawTable<(u32, Cell)>::reserve_rehash` (`ExecuteCellClosure0`) on an empty table without a block. The
frame is 112 bytes (six pushes, 56 bytes, the callee's return slot); region 1 the header, 32 bytes at
RDI. The cuts: the entry, and `post` after `fallible_with_capacity`, whose table is at 32 of the frame
(ghosts 24 to 26 its control bytes' address, mask and growth; 20 and 21 the old mask and items). `inPlace`
and `old` stop the walks where only a table with a block goes: the in-place rehash's first groups (and the overflow's panic), the
scan of the old control bytes and the old block's `free`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args.Seeds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The header, the one object. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 32)]

/-- The entry. -/
def entry : Cut2 := ProverX64V3Clmul.Shim.Callees.entryC 112 objs 32

/-- After `fallible_with_capacity`. -/
def post : Cut2 where
  i := 32
  rs := [(17, 120), (5, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, .var 20), (.r15, .var 21)]
  words := [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩,
    ⟨0, 80, 8, .var 13⟩, ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩, ⟨0, 32, 8, .var 24⟩,
    ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 26⟩]
  dirty := [(0, 0, 112)]

/-- The in-place rehash's first groups, and the capacity overflow's panic. -/
abbrev inPlace : List Nat := [158, 174, 319, 320]

/-- The old table's scan, and its block's `free`. -/
abbrev old : List Nat := [41, 140]

end

end ProverX64V3Clmul.Execute.SegRun.Args.Seeds
