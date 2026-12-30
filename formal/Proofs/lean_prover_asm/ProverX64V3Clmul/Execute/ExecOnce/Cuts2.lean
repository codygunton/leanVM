module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts1

/-!
# `execute_once` (x86-64): the cuts of the hint map's loop (134 to 231)

`Plan::new`'s loop over the hint map (`execute.rs`): for each entry `(pc, list)` in the map's
order, push the event `(list.ptr, list.len, k, NO_MARK)` (32 bytes) onto the events' `Vec`, set
`at[pc]` (the index table's `u32`) to the events' new length and add `list.len` to the hint offset
`k`. The map is a `hashbrown` table: 16 control bytes per group, a byte below `0x80` a full bucket,
bucket `j` the 32 bytes `32 (j + 1)` below the control bytes (`ProgramLaws.HintMapIn`).

The loop's state:
- the full slots left in the current group: R12's low 16 bits (ghost 40), the complement of
  `vpmovmskb`'s of the group's control bytes, less the slots taken;
- the current group's data base (R13, ghost 41): `ctrl - 512 g` for group `g`, bucket `16 g + b`
  at `32 (b + 1)` below it;
- the next group's control bytes (R14, ghost 42): `ctrl + 16 (g + 1)`;
- `k`, the hints so far (RBP at `item`, ghost 43; frame offset 40 at `bkt`, RDX at `put`);
- the items left (frame offset 16, ghost 44), the events' length `t` (frame offset 168, ghost 45);
- the events' `Vec` at frame offset 152 (capacity ghost 35, buffer ghost 34), the index table at
  424 (ghost 32), `n` at 48, `4 n` at 768, `max(main_frame, 2)` at 776.

The cuts (each walk's leaves in `ExecOnce.Walks2`):
- `grp0` (146): `h ≠ 0`, the first group's 16 control bytes (region 10, ghost 42, read-only,
  16-aligned: `vmovdqa`), R13 its address;
- `item` (152, `.LExecuteExecuteOnce_24`): the loop's head; an empty mask goes to `grp`, else `bkt`;
- `grp` (157, `.LExecuteExecuteOnce_25`): the next group (region 10 at R14), `k` also at frame
  offset 40 (`item` spilled it);
- `bkt` (164, `.LExecuteExecuteOnce_26`): the bucket of the mask's lowest slot (region 10, ghost 38,
  32 bytes, read-only, at `R13 - 32 ctz(R12) - 32`) and the event's slot at `buffer + 32 t`
  (region 11, ghost 39, 32 bytes); `t = capacity` calls `RawVec::grow_one` (178), `pc ≥ n` panics
  (`.LExecuteExecuteOnce_599`, `panic_bounds_check`, a cut of its own at 3377 so that the walk's
  only call leaf returns to `bkt`'s `ret`: a call's leaf needs the environment's return address,
  `Stop.RetOk`);
- `put` (194): the event pushed, `t` the new length (ghost 45, R15), `pc` in RBX (ghost 47), RBP
  still the bucket plus 32; the bucket (region 10) and the index table's slot `at[pc]` (region 11,
  ghost 46, 4 bytes); the next
  item to `item`, or past the last to `malloc(56 ⌈t / 1024⌉)` (212) or, with no chunk, to `p231`;
- `mr2` (213): after that `malloc` (RAX, ghost 48); null goes to `handle_error(8, _)`
  (`.LExecuteExecuteOnce_605`), an allocation failure's stop;
- `p231` (231, `.LExecuteExecuteOnce_35`): the chunks' buffer (RAX, ghost 48) and count (RBX, ghost
  49), R14's low byte `1` for no chunk (ghost 50), `t` (R15), `k` (RBP), `&events` at 472.

Each window's ghost is the edge's (`σ` in `Walks2`): the step proofs show it is the bucket, the
event's slot or the table's slot (`HintMapIn`, the events' block, `at`'s block).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The loop's frame words: the items left `rem` (16), `n` (48), the events' `Vec` (152: capacity,
buffer, length `len`), `4 n` (768), the clamp (776). -/
def lpWords (rem len : Sym) : List Write :=
  idxWords ++ [⟨0, 16, 8, rem⟩, ⟨0, 48, 8, nS⟩, ⟨0, 152, 8, .var 35⟩, ⟨0, 160, 8, .var 34⟩,
    ⟨0, 168, 8, len⟩, ⟨0, 768, 8, n4S⟩, ⟨0, 776, 8, .var 36⟩]

/-- The loop's registers past the first group: the mask (ghost 40), the group's data base (41), the
next group's control bytes (42). -/
def lpRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .var 40), (.r13, .var 41), (.r14, .var 42)]

/-- The bucket of the mask's lowest slot, plus 32 (RBP at 167): `R13 - 32 ctz(R12)`. -/
def bktS : Sym := .bin .sub .W64 (.var 41) (.bin .shl .W32 (.un .ctz .W32 (.var 40)) (.lit 5))

/-- The event's slot: `buffer + 32 t`. -/
def evS : Sym := .bin .add .W64 (.var 34) (.bin .shl .W64 (.var 45) (.lit 5))

/-- The index table's slot `at[pc]`: `table + 4 pc`. -/
def atS : Sym := .bin .add .W64 (.var 32) (.bin .mul .W64 (.var 47) (.lit 4))

/-- `.LExecuteExecuteOnce_22` + 12 (146): `h ≠ 0`; the first group (region 10, ghost 42). -/
def grp0 : Cut2 where
  i := 146
  rs := baseRs ++ [(42, 16)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 10 0)]
  words := lpWords (.var 33) (.lit 0)
  bounds := [alignFact 10 16]
  labels := baseLabels
  ro := baseRo ++ [10]
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_24` (152): the loop's head, `k` in RBP (ghost 43). -/
def item : Cut2 where
  i := 152
  rs := baseRs
  regs := lpRegs ++ [(.rbp, .var 43)]
  words := lpWords (.var 44) (.var 45)
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_25` (157): the next group (region 10 at R14, ghost 42). -/
def grp : Cut2 where
  i := 157
  rs := baseRs ++ [(42, 16)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 41), (.r14, .ptr 10 0), (.rbp, .var 43)]
  words := lpWords (.var 44) (.var 45) ++ [⟨0, 40, 8, .var 43⟩]
  bounds := [alignFact 10 16]
  labels := baseLabels
  ro := baseRo ++ [10]
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_26` (164): the bucket (region 10, ghost 38) and the event's slot (region
11, ghost 39), `k` at frame offset 40. -/
def bkt : Cut2 where
  i := 164
  ret := 179
  rs := baseRs ++ [(38, 32), (39, 32)]
  regs := lpRegs
  words := lpWords (.var 44) (.var 45) ++ [⟨0, 40, 8, .var 43⟩]
  aliases := [(bktS, 10, 32), (evS, 11, 0)]
  labels := baseLabels
  ro := baseRo ++ [10]
  born := [11]
  dirty := [(0, 0, frameSize)]

/-- 194: the event pushed (the length `t + 1`, ghost 45), `pc` in RBX (ghost 47), `k` in RDX; the
bucket (region 10) and `at[pc]` (region 11, ghost 46). -/
def put : Cut2 where
  i := 194
  ret := 213
  rs := baseRs ++ [(38, 32), (46, 4)]
  regs := lpRegs ++ [(.rbp, bktS), (.rbx, .var 47), (.rdx, .var 43), (.r15, .var 45)]
  words := lpWords (.var 44) (.var 45)
  aliases := [(bktS, 10, 32), (atS, 11, 0)]
  labels := baseLabels
  ro := baseRo ++ [10]
  born := [11]
  dirty := [(0, 0, frameSize)]

/-- The chunks: `⌈t / 1024⌉`, as `lea 1023(%r15); shr $10` forms it. -/
def chunksS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 45) (.lit 1023)) (.lit 10)

/-- After `malloc(56 ⌈t / 1024⌉)` (213): its result (ghost 48), the chunks (ghost 49). -/
def mr2 : Cut2 where
  i := 213
  ret := 3414
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 48), (.rbx, .var 49), (.rbp, .var 43), (.r15, .var 45)]
  words := lpWords (.var 44) (.var 45) ++ [⟨0, 472, 8, .ptr 0 152⟩]
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_35` (231): the chunks' buffer (ghost 48) and count (49), R14 (ghost 50,
its low byte `1` for no chunk), `t` (R15), `k` (RBP), `n` (R13), `&events` at 472; its walk calls
`__tls_get_addr` (243), which returns to 244 (`ExecOnce.Cuts3`). -/
def p231 : Cut2 where
  i := 231
  ret := 244
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 48), (.rbx, .var 49), (.rbp, .var 43), (.r13, nS),
    (.r14, .var 50), (.r15, .var 45)]
  words := idxWords ++ [⟨0, 48, 8, nS⟩, ⟨0, 152, 8, .var 35⟩, ⟨0, 160, 8, .var 34⟩,
    ⟨0, 168, 8, .var 45⟩, ⟨0, 472, 8, .ptr 0 152⟩, ⟨0, 768, 8, n4S⟩, ⟨0, 776, 8, .var 36⟩]
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The cuts of P1 up to 231, and the bounds panic's block (3377, `.LExecuteExecuteOnce_599`), a
dead leaf. -/
def cuts2 : List Nat := cuts1 ++ [146, 152, 157, 164, 194, 213, 231, 3377]

end

end ProverX64V3Clmul.Execute.ExecOnce
