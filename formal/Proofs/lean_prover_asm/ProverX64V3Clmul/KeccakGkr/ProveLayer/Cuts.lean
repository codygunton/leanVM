module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverAsm.Statement.KeccakGkr.Layer
public import Bridge.ProverAsm.Statement.Tables

/-!
# `prove_layer`'s frame: its regions and the prologue's cuts (x86-64)

`prover::prove_layer(out, ps, witness, scratch, step, claim)` of the pinned `x86v3clmul` tier, as
the ingested code `ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code` (11482 directives, 10440
instructions). The walks take its literal jump table `ProverProveLayer.jumpTargets` (`jt`), which
the ingestion writes out (rule 19).

The regions every cut has, in this order:

- `0`, the frame (ghost `17`, `56` bytes): RBP and the five callee-saved registers pushed, the
  return address; RBP the frame pointer at offset `40`;
- `1` the result (RDI, ghost `5`, `456` bytes: a `Claim`); `2` the transcript (RSI, ghost `4`,
  `psSize`); `3` the witness (RDX, ghost `3`, `88`, read-only); `4` the scratch (RCX, ghost `2`,
  `48`); `5` the claim (R9, ghost `9`, `456`, read-only);
- `6` to `12` the GOT slots of `gots` (ghosts `18` to `24`), read-only label regions;
- `13` on, the constants `proveLayerTables` (`consts`, ghosts `25` on), read-only label regions,
  aligned as `tableAlign` says. The cuts state no word of them: a segment that needs a constant's
  value reads it from `ProveLayerPre`'s `TablesAt`;
- from `f` on, the local area (`locR`, ghost `locG`): `andq $-32, %rsp; subq $32, %rsp`
  (directives `8`, `9`) realign RSP to `A - 32` for `A` the pushes' base rounded down to `32`; the
  stack probe (`.LBB228_1`, directives `13` to `17`) and `subq $704, %rsp` (`18`) leave RSP at
  `A - 74464`. The local area is the `74480` bytes from `A - 74480`: RSP `16` bytes into it, the
  `16` below RSP where a call pushes its return address. Its base is `16`-aligned and its offset
  `16` is `32`-aligned (`locAlign`). It lies on the stack below the frame, the outer memory of
  `At2`, so it is born.

The prologue's cuts: `entry` (directive `0`), `f` (`10`, after the realignment: the local area new
at the edge), `body` (`19`, after the probe and the frame's reservation).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jump table of `code`, written out by the ingestion. -/
abbrev jt : List (Nat × Nat) := ProverX64V3Clmul.KeccakGkr.ProverProveLayer.jumpTargets

/-- The runtime's functions `prove_layer` calls through their GOT slots, in `runtimeSyms`' order. -/
def gots : List Label := ["malloc", "calloc", "posix_memalign", "free", "memcpy", "memset", "syscall"]

/-- The constants, each its label and byte count. -/
def consts : List (Label × Nat) :=
  ProverAsm.Statement.KeccakGkr.proveLayerTables.map fun t ↦ (t.1, t.2.length)

/-- The constants' label regions, from region `r0`. -/
def constLabs (r0 : Nat) : List (Label × Nat) := consts.mapIdx fun j c ↦ (c.1, r0 + j)

/-- The constants' regions, from region `r0`: read-only. -/
def constRo (r0 : Nat) : List Nat := (List.range consts.length).map (r0 + ·)

/-- The constants' alignment, from region `r0` (`tableAlign`). -/
def constAl (r0 : Nat) : List (Sym × Nat) :=
  consts.mapIdx fun j c ↦ alignFact (r0 + j) (ProverAsm.Statement.tableAlign c.1)

/-- The entry's regions but the frame: the result (RDI, 456), the transcript (RSI, 288), the
witness (RDX, 88), the scratch (RCX, 48), the claim (R9, 456). -/
def entryRest : List (Nat × Nat) :=
  [(Reg64.rdi.idx, 456), (Reg64.rsi.idx, 288), (Reg64.rdx.idx, 88), (Reg64.rcx.idx, 48),
    (Reg64.r9.idx, 456)]

/-- The first constant's region. -/
abbrev constR : Nat := 13

/-- The entry's label regions: the GOT slots, then the constants. -/
def elabs : List (Label × Nat) := gotLabs gots ++ consts

/-- The read-only regions: the witness, the claim, the GOT slots, the constants. -/
def roRs : List Nat := [3, 5] ++ gotRo 5 gots.length ++ constRo constR

/-- **The entry**: the frame (48 bytes), `entryRest`, the GOT slots' words, the constants' alignment. -/
def entry : Cut2 :=
  Cut2.entry 48 entryRest elabs (gotWords 5 gots) 0 roRs (constAl constR)

/-- The local area's ghost. -/
abbrev locG : Nat := 100

/-- The local area's region. -/
def locR : Nat := constR + consts.length

/-- The local area's bytes. -/
abbrev locBytes : Nat := 74480

/-- The regions from `f` on. -/
def baseRs : List (Nat × Nat) := entry.rs ++ [(locG, locBytes)]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The words every cut from `f` on states: the pushes, the GOT slots. -/
def baseW : List Write := pushW ++ gotWords 5 gots

/-- The label regions from `f` on, the entry's. -/
def baseLabs : List (Label × Nat) := elabs.mapIdx fun j q ↦ (q.1, 6 + j)

/-- The local area's alignment: its base `16`-aligned, its offset `16` (RSP after the prologue)
`32`-aligned. -/
def locAlign : List (Sym × Nat) := [alignFact locR 16, alignFactAt locR 16 32]

/-- The arguments' registers, as at the entry. -/
def argRegs : List (Reg64 × Sym) :=
  [(.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0), (.rcx, .ptr 4 0), (.r8, .var 8),
    (.r9, .ptr 5 0)]

/-- The callee-saved registers but RBP, as at the entry. -/
def savedRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The cuts' common fields from `f` on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := baseRs
  regs := (.rbp, .ptr 0 40) :: regs
  words := baseW ++ words
  labels := baseLabs
  bounds := constAl constR ++ locAlign
  ro := roRs
  born := [locR]
  dirty := [(0, 0, 48)]

/-- **After the realignment** (directive `10`): RSP `74448` bytes into the local area. -/
def f : Cut2 := base 10 ((.rsp, .ptr locR 74448) :: argRegs ++ savedRegs) []

/-- **After the stack probe and the frame's reservation** (directive `19`): RSP `16` bytes into the
local area, R11 the probe's end, `720` bytes into it. The body's segments start here. -/
def body : Cut2 :=
  base 19 ((.rsp, .ptr locR 16) :: (.r11, .ptr locR 720) :: argRegs ++ savedRegs) []

/-- The prologue's cuts. -/
def prologueCuts : List Nat := [10, 19]

/-- **The calls of stop entries** in `prove_layer`'s code, `96` (`raw_vec::handle_error`, the
panics, `resume_unwind`, `expect_failed`, `panic_in_cleanup`). A walk stops at them. -/
def stopSites : List Nat :=
  [151, 521, 730, 2472, 2678, 5076, 5316, 8144, 8175, 8186, 9376, 9941, 9948, 9961, 9966, 9971,
    9977, 9991, 9996, 10001, 10007, 10018, 10023, 10049, 10056, 10079, 10109, 10118, 10128, 10136,
    10141, 10183, 10190, 10213, 10250, 10256, 10266, 10272, 10320, 10327, 10350, 10379, 10389,
    10400, 10407, 10417, 10422, 10446, 10452, 10462, 10472, 10482, 10486, 10493, 10498, 10502,
    10507, 10511, 10520, 10525, 10530, 10535, 10540, 10545, 10550, 10555, 10560, 10566, 10572,
    10577, 10582, 10590, 10597, 10602, 10606, 10610, 10615, 10620, 10625, 10641, 10655, 10662,
    10670, 10678, 10685, 10691, 10696, 10701, 10708, 10714, 10719, 10724, 10731, 10736, 10741,
    11364]

/-- **The calls of `raw_vec::handle_error`** among `stopSites`, `34`: the allocation failures'
stops, the only ones `ProveLayerSpec` (a `SpecOrAlloc`) admits. -/
def allocSites : List Nat :=
  [151, 521, 2472, 5076, 8144, 10379, 10482, 10498, 10502, 10507, 10520, 10525, 10530, 10535,
    10540, 10545, 10550, 10555, 10560, 10566, 10572, 10577, 10582, 10597, 10602, 10615, 10620,
    10625, 10696, 10714, 10719, 10724, 10736, 10741]

/-- **The internal panics** among `stopSites`, `62`, each refuted by the walk that meets it
(decision 14(c)): `panic_bounds_check` (`24`: 9376, 9966, 9971, 9996, 10007, 10018, 10023, 10136,
10141, 10389, 10446, 10452, 10462, 10472, 10590, 10641, 10655, 10662, 10670, 10678, 10685, 10691,
10708, 10731), `slice_index_fail` (`14`: 8175, 8186, 9941, 9948, 9991, 10001, 10056, 10128, 10190,
10250, 10266, 10327, 10407, 10493), `unwrap_failed` (`8`: 10049, 10079, 10183, 10213, 10320, 10350,
10400, 10417), `expect_failed` (`1`: 9961, `PowerField::new`'s), `panic_const_div_by_zero` (`5`:
10422, 10486, 10511, 10606, 10610), `panic_fmt` (`5`: 9977, 10109, 10118, 10256, 10272),
`resume_unwind` (`4`: 730, 2678, 5316, 10701, the dispatches' panic payloads), `panic_in_cleanup`
(`1`: 11364, a landing pad's). -/
def panicSites : List Nat :=
  [730, 2678, 5316, 8175, 8186, 9376, 9941, 9948, 9961, 9966, 9971, 9977, 9991, 9996, 10001, 10007,
    10018, 10023, 10049, 10056, 10079, 10109, 10118, 10128, 10136, 10141, 10183, 10190, 10213,
    10250, 10256, 10266, 10272, 10320, 10327, 10350, 10389, 10400, 10407, 10417, 10422, 10446,
    10452, 10462, 10472, 10486, 10493, 10511, 10590, 10606, 10610, 10641, 10655, 10662, 10670,
    10678, 10685, 10691, 10701, 10708, 10731, 11364]

/-- The stop sites are the allocation failures' and the internal panics', and no site is both. -/
theorem stopSites_split : ∀ i ∈ stopSites, (i ∈ allocSites ∨ i ∈ panicSites) ∧
    ¬(i ∈ allocSites ∧ i ∈ panicSites) := by
  decide

/-- **The four dispatch sites**: each `parallel::drain` call and the inline path's call of the
dispatched closure (`pack_products_buckets`', `skip_sums`', `Layer::tables`', `Round::fold`'s). -/
def dispSites : List (Nat × Nat) := [(660, 738), (2610, 2686), (5246, 5324), (7153, 7228)]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
