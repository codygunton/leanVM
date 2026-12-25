module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.Tables
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `table_sumcheck::prove`'s cuts

`prove(inputs, zeta, ps)` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.TableSumcheckProve.code` (6348 directives: its labels but `.Ltmp`, its
instructions, and its alignment directives but the five that pad nothing; the walks use its literal
`jumpTargets`). RDI the result, RSI the six `TableInput`s, RDX and RCX the point `zeta`, R8 the
`ProverState`. `docs/ai/prover-fv/drafts/TableSumcheck-directives.txt` lists the directives of its
calls and blocks with their assembly lines.

- the frame (region 0): RBP and five callee-saved registers pushed, 48 bytes below the return
  address; RBP the frame pointer at offset 40;
- the six `TableInput`s at RSI (region 1, read-only, ghost 4): 576 bytes;
- the runtime's GOT slots it calls through (`gots`, regions 2 to 8, ghosts 18 to 24), label regions
  of the entry;
- the constants and statics the body reads RIP-relative (`consts`: `tableConsts`' first eight,
  `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT`), read-only label regions, each aligned as `tableAlign`
  says, the eight constants' bytes as words (`constW`): at the entry regions 9 to 19 (ghosts 25 to
  35), from `f` on regions 11 to 21 (ghosts 400 to 410), after the local area and the return slot and
  before a cut's own regions (from 22);
- `andq $-64, %rsp; subq $3840, %rsp` (directives 8, 9): a 64-aligned local area (region 9, ghost
  25, new at `f`, its base the realigned RSP), and the 8 bytes below it, the callees' return slot
  (region 10, ghost 26, the alias `ptr 9 (-8)`).

The cuts, by the Rust (`table_sumcheck.rs:395-469`), each block of cuts in its own module (the
phases of `drafts/TableSumcheck-plan.md`): `F` (`Form::new` per input, from `f`), `E` (`eq_table`,
`chi`), `M` (the round loop's head and the tables' messages), `X` (`expand` from eight rows a
half, its dispatch), `R` (the round polynomial and the transcript), `B` (the binds, `fold_and_message`
and its dispatch), `C` (the claims), `RET` (the result and the drops).

Ghosts: the fixed ones (2, 3, 4, 5, 8 the entry's RCX, RDX, RSI, RDI, R8; 16 the return address); 17
the frame's base; 4 the `TableInput`s; 18 to 24 the GOT slots; 25 the local area's base, 26 the
return slot's; 400 to 410 the constants.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The runtime's functions the body calls through their GOT slots, in `runtimeSyms`' order. -/
def gots : List Label := ["malloc", "calloc", "posix_memalign", "free", "memcpy", "memmove", "syscall"]

/-- The body's own constants, `tableConsts`' first eight: `.LCPI336_0` to `.LCPI336_3`, `.LCPI336_5` to
`.LCPI336_7`, `oneLabel`. -/
def ownConsts : List (Label × List UInt8) := ProverAsm.Statement.Bus.tableConsts.take 8

/-- The constants the body reads RIP-relative: the labels and sizes of `ownConsts`; then the statics its
inlined dispatches read, at the sizes they read (the padding is never read, and may be unmapped):
`TOPOLOGY`'s 20 bytes, `POOL`'s 12, `GLOBAL_PANIC_COUNT`'s 8. -/
def consts : List (Label × Nat) :=
  ownConsts.map (fun t => (t.1, t.2.length)) ++
    [(ProverAsm.Runtime.topologyLabel, ProverAsm.Runtime.topoBytes),
      (ProverAsm.Runtime.poolLabel, ProverAsm.Runtime.poolStaticBytes),
      (ProverAsm.Runtime.globalPanicCountLabel, 8)]

/-- The constants' regions from `f` on: ghosts 400 on. -/
def constRs : List (Nat × Nat) := consts.mapIdx fun j c => (400 + j, c.2)

/-- The constants' labels, from region `r0`. -/
def constLabs (r0 : Nat) : List (Label × Nat) := consts.mapIdx fun j c => (c.1, r0 + j)

/-- The constants' regions, from region `r0`: read-only. -/
def constRo (r0 : Nat) : List Nat := (List.range consts.length).map (r0 + ·)

/-- The little-endian word of the 8 bytes from `o` of `bs`, zero past its end. -/
def wordAt8 (bs : List UInt8) (o : Nat) : Nat :=
  ((List.range 8).map fun i => (bs.getD (o + i) 0).toNat * 256 ^ i).sum

/-- A constant's bytes as words of 8 bytes, then its last `len % 8` bytes as one word (`.LCPI336_7` has 4). -/
def bytesW (r : Nat) (bs : List UInt8) : List Write :=
  (List.range (bs.length / 8)).map (fun i => (⟨r, 8 * i, 8, .lit (wordAt8 bs (8 * i))⟩ : Write)) ++
    if bs.length % 8 = 0 then [] else
      [⟨r, 8 * (bs.length / 8), bs.length % 8, .lit (wordAt8 bs (8 * (bs.length / 8)))⟩]

/-- The eight constants' bytes as words, from region `r0`. -/
def constW (r0 : Nat) : List Write := (ownConsts.mapIdx fun j t => bytesW (r0 + j) t.2).flatten

/-- The constants' alignment, from region `r0` (`tableAlign`). -/
def constAl (r0 : Nat) : List (Sym × Nat) :=
  consts.mapIdx fun j c => alignFact (r0 + j) (ProverAsm.Statement.tableAlign c.1)

/-- The entry: the frame (48 bytes), the six `TableInput`s (region 1), the GOT slots (regions 2 to 8)
and the constants (regions 9 to 19). -/
def entry : Cut2 :=
  Cut2.entry 48 [(4, 576)] (gotLabs gots ++ consts) (gotWords 1 gots ++ constW 9) 0 (gotRo 1 7 ++ constRo 9)
    (constAl 9)

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 1 gots

/-- The GOT slots' label regions. -/
def labs : List (Label × Nat) := gots.mapIdx fun j l => (gotLabel l, 2 + j)

/-- The regions every cut from `f` on has: the frame, the `TableInput`s, the GOT slots, the local area
(region 9, ghost 25) and the callees' return slot below it (region 10, ghost 26). -/
def baseRs : List (Nat × Nat) :=
  [(17, 56), (4, 576), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8), (23, 8), (24, 8), (25, 3840), (26, 8)]

/-- The read-only regions: the `TableInput`s and the GOT slots. -/
def roRs : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The local area's alignment. -/
def alignB : List (Sym × Nat) := [alignFact 9 64, alignFact 9 32, alignFact 9 16]

/-- After the realignment (directive 10): RSP the local area's base; the arguments in their registers.
The first walk from it ends at `malloc(1344)` (directive 33), which returns to 34. -/
def f : Cut2 where
  i := 10
  rs := baseRs ++ constRs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rdi, .var 5), (.rsi, .ptr 1 0), (.rdx, .var 3),
    (.rcx, .var 2), (.r8, .var 8)]
  words := pushW ++ gotW ++ constW 11
  labels := labs ++ constLabs 11
  aliases := [(.ptr 9 (-8), 10, 0)]
  bounds := alignB ++ constAl 11
  ro := roRs ++ constRo 11
  born := [9, 10]
  ret := 34
  dirty := [(0, 0, 48)]

/-- A cut from `f` on: the frame, the `TableInput`s, the GOT slots, the local area and the return slot
(`f`'s), the constants (`constRs`, regions 11 to 21), then the regions `rs` (from 22); `ret` the
directive after the call that walks from it reach, `dirty` its dirty ranges besides the frame's. -/
def cut2 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  rs := baseRs ++ constRs ++ rs
  regs := (.rsp, .ptr 9 0) :: (.rbp, .ptr 0 40) :: regs
  words := pushW ++ gotW ++ constW 11 ++ words
  labels := labs ++ constLabs 11
  aliases := (.ptr 9 (-8), 10, 0) :: al
  bounds := alignB ++ constAl 11
  ro := roRs ++ constRo 11 ++ ro
  born := [9, 10] ++ born
  ret := ret
  dirty := (0, 0, 48) :: dirty

/-- `IN_TASK`'s address: ghost 35. -/
abbrev taskG : Nat := 35

/-- **A cut from the rounds' loop on** (`E`'s `__tls_get_addr` of `IN_TASK`, directive 1280, on):
`cut2` with `IN_TASK`'s byte the shared region 22 (ghost 35, one byte, writable: a dispatch sets it
and clears it), its address the word at `slot(%rsp)` (`88`; the claims keep it at `32`), the byte
`task` (`0` outside a dispatch). A cut's own regions follow, from 23. -/
def cut3 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (task : Sym := .lit 0)
    (ret : Nat := 0) (dirty : List (Nat × Nat × Nat) := []) (slot : Nat := 88) : Cut2 :=
  cut2 i regs (⟨9, slot, 8, .ptr 22 0⟩ :: ⟨22, 0, 1, task⟩ :: words) ((taskG, 1) :: rs) al ro born ret
    (dirty ++ [(22, 0, 1)])

/-- The cuts' directives. -/
def cuts : List Nat := [10]

end

end ProverAsm.Bus.X64.Table
