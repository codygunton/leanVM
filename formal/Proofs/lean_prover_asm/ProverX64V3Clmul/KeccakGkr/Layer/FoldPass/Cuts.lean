module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12

/-!
# `Round::fold`'s pass closure: its cuts (x86-64)

The cut proof of `ProverSumsClosure12` (`Round::pass`' claim closure as `Round::fold` calls it) runs
on these cuts (`Cut2`), each a template at a directive. The regions:

- `0`, the entry frame (ghost `17`, `1528` bytes): the `1464` bytes of locals and the `8` below them,
  where a call pushes its return address, then the six pushes and the return address; RSP after the
  prologue is region offset `8`, so frame offset `o` of the code is region offset `o + 8`;
- `1`, the closure (ghost `5`, RDI at the entry, `16` bytes): `[&view, &run]`;
- `2`, `3`, `4`, the GOT slots of `calloc`, `memset` and `memcpy` (ghosts `18`, `19`, `20`);
- `5`, the slots' view (ghost `22`, `24` bytes): `[slots, 1, T]`;
- `6`, the thread's `WORKER_ID` (ghost `23`): `__tls_get_addr`'s result (ghost `29`) plus its
  `@DTPOFF`;
- `7`, the run closure (ghost `24`, `24` bytes); `8`, the worker's slot (ghost `25`, `640` bytes).

The other ghosts: `30`, `31` the view's words `8` and `16` (the chunk's width and `T`), `32` the
worker.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `WORKER_ID`'s `tls_index` and its offset in the thread's block. -/
def tlsldL : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"
def dtpoffL : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The runtime's functions called through their GOT slots. -/
def gots : List Label := ["calloc", "memset", "memcpy"]

/-- The cuts the walks stop at. -/
def cuts : List Nat := [13, 14, 16, 17, 33, 1019, 61, 1041, 1056]

/-- The entry: the frame (region 0, RSP at its offset `1520`), the closure (region 1, RDI), the
GOT slots. -/
def entry : Cut2 := Cut2.entryGot 1520 [(5, 16)] gots 0

/-- The pushed registers and the return address, in the entry frame. -/
def savedWords : List Write :=
  [⟨0, 1520, 8, .var 16⟩, ⟨0, 1472, 8, .var 1⟩, ⟨0, 1480, 8, .var 12⟩, ⟨0, 1488, 8, .var 13⟩,
    ⟨0, 1496, 8, .var 14⟩, ⟨0, 1504, 8, .var 15⟩, ⟨0, 1512, 8, .var 7⟩]

/-- The GOT slots' words. -/
def gotWords3 : List Write :=
  [⟨2, 0, 8, .label "calloc"⟩, ⟨3, 0, 8, .label "memset"⟩, ⟨4, 0, 8, .label "memcpy"⟩]

/-- The GOT slots' labels. -/
def labs : List (Label × Nat) :=
  [("calloc@GOTPCREL", 2), ("memset@GOTPCREL", 3), ("memcpy@GOTPCREL", 4)]

/-- The entry's regions. -/
def rs5 : List (Nat × Nat) := [(17, 1528), (5, 16), (18, 8), (19, 8), (20, 8)]

/-- **Before `__tls_get_addr`** (directive `13`): the pushes done, the view a region (ghost `22`,
the closure's word `0`). -/
def c13 : Cut2 where
  i := 13
  rs := rs5 ++ [(22, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 5 0), (.r13, .var 3), (.r15, .var 4),
    (.rdi, .label tlsldL)]
  words := savedWords ++ gotWords3
  dirty := [(0, 0, 1520)]
  labels := labs
  ro := [1, 2, 3, 4, 5]
  ret := 14

/-- The edge to `c13`: the view. -/
def σ13 : List (Nat × Sym) := [(22, .load 1 0 8)]

/-- **After `__tls_get_addr`** (directive `14`): RAX its result (ghost `29`). -/
def c14 : Cut2 where
  i := 14
  rs := rs5 ++ [(22, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 5 0), (.r13, .var 3), (.r15, .var 4),
    (.rax, .var 29)]
  words := savedWords ++ gotWords3
  dirty := [(0, 0, 1520)]
  labels := labs
  ro := [1, 2, 3, 4, 5]

/-- **The thread's `WORKER_ID`** (directive `16`): a region at RAX plus its `@DTPOFF`; RCX, RDX the
view's words `8`, `16` (ghosts `30`, `31`). -/
def c16 : Cut2 where
  i := 16
  rs := c14.rs ++ [(23, 8)]
  regs := c14.regs ++ [(.rcx, .var 30), (.rdx, .var 31)]
  words := c14.words
  aliases := [(.bin .add .W64 (.var 29) (.label dtpoffL), 6, 0)]
  dirty := c14.dirty
  labels := labs
  ro := [1, 2, 3, 4, 5, 6]

/-- The edge to `c16`. -/
def σ16 : List (Nat × Sym) :=
  [(23, .bin .add .W64 (.var 29) (.label dtpoffL)), (30, .load 5 8 8), (31, .load 5 16 8)]

/-- Slot `W`'s address, `W` the worker times the chunk's width: `slots + 640 W`, as the code
computes it. -/
def slotOf (W : Sym) : Sym :=
  .bin .add .W64 (.load 5 0 8)
    (.bin .shl .W64 (.bin .add .W64 W (.bin .mul .W64 W (.lit 4))) (.lit 7))

/-- **The worker's slot** (directive `17`): RAX the worker (ghost `32`); the run closure (region 7)
and the slot (region 8). -/
def c17 : Cut2 where
  i := 17
  rs := c16.rs ++ [(24, 24), (25, 640)]
  regs := c14.regs.filter (·.1 != .rax) ++ [(.rax, .var 32), (.rcx, .var 30), (.rdx, .var 31)]
  words := c14.words
  aliases := [(.load 1 8 8, 7, 0), (slotOf (.bin .mul .W64 (.var 32) (.var 30)), 8, 0)]
  dirty := c14.dirty
  labels := labs
  ro := [1, 2, 3, 4, 5, 6, 7]

/-- The edge to `c17`. -/
def σ17 : List (Nat × Sym) :=
  [(32, .load 6 0 8), (24, .load 1 8 8), (25, slotOf (.bin .mul .W64 (.load 6 0 8) (.var 30)))]

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
