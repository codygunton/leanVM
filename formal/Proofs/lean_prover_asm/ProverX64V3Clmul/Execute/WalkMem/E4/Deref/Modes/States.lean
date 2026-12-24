module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' walks' states

From the mode's dispatch (`4854`, `.LBB484_722`) to the bumps (`5262`, `.LBB484_791`). R14 is
`a2`, R10 `a3`, R13 `pc + 2`; the mode byte at `448(%rsp)` (`0` `Cell`, `1` `Pc`, `2` `Fp`).

| directive | what |
|---|---|
| `4854` | the dispatch; `Pc`/`Fp`: `k`'s stride against the strides' count (`GPow::extend`, `6816`, `6826`) |
| `4981` | `Cell`, `a2 < used`: the cell `a2` (R13) read; written: its word spilled, `a3` covered (`Mem::grow`, `6937`) |
| `5190` | `Cell`, `a2` unwritten, `a3 < used`: the cell `a3` (R15) read; written: its word spilled, `a2` covered (`6949`) |
| `5007`, `5216` | the cell `a3` (R15), `a2` (R13) put: `Mem::conflict` (`6868`, `6913`), `Mem::spread` (`5043`, `6969`) |
| `5259` | neither written: `Mem::link(a2, a3)` |
| `4870`, `4926` | `Pc`/`Fp`: `g^k` (`Deref.sPow`), its home slot |
| `4899`, `4956` | its tag byte; `4907`, `4964` the probe loop; a miss: `Index::insert` (`5050`, `5119`) |
| `5053`, `5122` | `g^k` again, spilled; `a2` covered (`6836`, `6842`) |
| `5074`, `5143` | the cell `a2` (R13) put: `Mem::conflict` (`6775`, `6796`), `Mem::spread` (`5112`, `5181`) |

An error (a conflict, a spread's) is copied to the result and leaves at `7658`. Every state is
`handlerS` (`WalkMem/Bridge.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A covered cell read in register `r`, before its word is spilled at `1024(%rsp)` and
`1680(%rsp)`, R11 the `Mem`: region `5` its page's entry (read-only), `6` the cell. -/
def sRead (r : Reg64) : SState :=
  handlerS [8, 32] [5] [(.r11, .ptr 2 0)] []
    [(entryOf (.un .trunc .W32 (.reg r)), 5, 0), (cellOf 5 (.reg r), 6, 0), (cellOf' 5 (.reg r), 6, 0)]
    [] [alignFactAt 0 1032 16, alignFactAt 0 1688 16]

/-- `g^k` (`4870`, `4926`), the reduction constant `27` at `128(%rsp)` known. -/
def sPowK (k : Sym) : SState :=
  { sPow k with known := (sPow k).known ++ c27Words }

/-- `g^k` again (`5053`, `5122`), RBX `k % 64`, the reduction constant known. -/
def sPowB : SState := { s5053 with known := s5053.known ++ c27Words }

/-- At a probe loop's head, R11 the `Mem`. -/
def sSlotM (p i : Reg64) : SState :=
  handlerS [16] [5] [(.r11, .ptr 2 0)] [] [(slotOf p i, 5, 0)]

/-- **A call's walk** (from the `call`): the return address pushed, the registers but RSP kept. -/
def callLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] &&
    allRegs.all fun r ↦ decide (r = .rsp) || S.reg r == some (.reg r)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
