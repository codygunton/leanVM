module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E3.ErrExit

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64): the code's shape

Every hint handler of `walk::<Mem>` inlines `Mem`'s `Machine::put` (`execute.rs:688`) of a cell `a`
and a word `v` staged in the frame (`q(%rsp)`, three lanes), as in `FieldLimbs`' limb `0`
(directives of `ExecuteMem.code`):

| directive | what |
|---|---|
| `3155` (`.LBB484_529`) | `iG`: `Mem::grow(ma, a)` (`3159`), back at `jG = 3160`, then the lookup |
| `1793` (`.LBB484_288`) | `iL`: the page's entry (its bound's panic), the cell's state byte; written: the word compared (`cmpq %rbp, (%rax)`, `cmpq $0, 8(%rax)`, `cmpq $0, 16(%rax)`), another one `iC`; else the store (`1813`) |
| `1821` | `iA`: the cell written, CL (`lk`) whether it was linked |
| `1822`–`1824` | CL `1`: `Mem::spread(144(%rsp), ma, a, q(%rsp))` (`.LBB484_530`, `3167`), back at `jS = 3168`; else `iN = 1825` |
| `3168`–`3170` | the spread's `Ok` (`-1` at `144(%rsp)`): `iN2 = 3171`; else `.LBB484_1185` stages the error at `752(%rsp)` and falls into `iE = 8144` |
| `3135` (`.LBB484_527`) | `iC`: `Mem::conflict(144(%rsp), ma, a, q(%rsp))` (`3142`), back at `jC = 3143`, the error's bytes `9` on staged at `464(%rsp)`; its `Ok`, never, `iCok = 1822`; else `iSt = 8118` (`.LBB484_1179`) |
| `8118`, `8144` | the error staged at `752(%rsp)`, then written to the result (`.LBB484_1186`), the error exit `7658` |

The op handlers' copies (`eShape`) stage the error as `E3/ErrExit` does instead: RAX, CL and EDX
its bytes `0` to `11`, its bytes `12` on at `464(%rsp)` (after the conflict, then `iSt = 8094`) or
at `752(%rsp)` (after the spread), then `iE = 8113` writes the result. A copy's lookup may also set
registers the code reads past the put (`rk`: the cell, its page, its index), which the later walks
keep.

`KECCAK`'s copy (`E5`) calls `Mem::conflict` and `Mem::spread` into `1024(%rsp)` (`eo`) and its
errors go from the calls' returns to the error exit with byte merges (`direct`, checked by
`exitLeafOk`).

`PutCode` names these directives and registers for one copy of the code, and the checks below
(`Bool`s, decided at each copy) state what the walks between them must do.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The page table's entry of the cell `a` (a `u32`, as the code takes it): the table's pointer (`8`
of the `Mem`) plus `8 (a >> 16)`. -/
def ptAS (a : Sym) : Sym :=
  .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 a) (.lit 16))
    (.lit 8))

/-- The page table's entry of the cell in `r`: the table's pointer (`8` of the `Mem`) plus
`8 (r >> 16)` (`movl %ebx, %r12d; shrl $16, %r12d; movq 8(%r13), %rax; movq (%rax,%r12,8), %rdx`,
directives `1794`–`1801`). -/
def ptA (r : Reg64) : Sym := ptAS (.reg r)
/-- The cell `r`'s address in its page (region `pr`): `32 (r & 0xFFFF)` past the page, `r` a
`u32` zero-extended (`movzwl %bx, %ecx; shll $5, %ecx; leaq (%rdx,%rcx), %rax`). -/
def cellAS (pr : Nat) (a : Sym) : Sym :=
  .bin .add .W64 (.load pr 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 a) (.lit 5))

/-- `cellAS` of a register. -/
def cellA (pr : Nat) (r : Reg64) : Sym := cellAS pr (.reg r)

/-- At a put's lookup, in general: the registers `pre` known, the cell `a`; region `5` the page's
entry (read-only), `6` the cell's 32 bytes; the frame's offsets `al` 16-aligned. -/
def lookSG (pre : List (Reg64 × Sym)) (a : Sym) (al : List Nat) : SState :=
  handlerS [8, 32] [5] pre [] [(ptAS a, 5, 0), (cellAS 5 a, 6, 0)] [] (al.map (alignFactAt 0 · 16))

/-- At a put's lookup: the `Mem` in `mr`, the cell in `r`; region `5` the page's entry (read-only),
`6` the cell's 32 bytes. -/
def lookS (mr r : Reg64) : SState := lookSG [(mr, .ptr 2 0)] (.reg r) []

/-- No extra region. -/
def putS0 : SState := handlerS [] [] [] []

/-- **One copy of the inlined put**: its directives, its registers, the frame slot of its word. -/
structure PutCode where
  /-- `Mem::grow`'s block and its call's return. -/
  iG : Nat
  jG : Nat
  /-- The lookup, and the return of its page bound's panic call (`panic_bounds_check`). -/
  iL : Nat
  jP : Nat
  /-- The store's cut: the cell written, CL whether it was linked. -/
  iA : Nat
  /-- `Mem::conflict`'s block, its call's return, the return's `Ok` branch (never taken), the
  error's second staging (`.LBB484_1179`). -/
  iC : Nat
  jC : Nat
  iCok : Nat
  iSt : Nat
  /-- The error's exit block (`.LBB484_1186`). -/
  iE : Nat
  /-- `Mem::spread`'s return. -/
  jS : Nat
  /-- The handler's continuations: the cell was not linked; `Mem::spread` returned `Ok`. -/
  iN : Nat
  iN2 : Nat
  /-- The word's frame slot: its lanes at `q(%rsp)`, `q + 8`, `q + 16` (region `0`'s `q + 8` on). -/
  q : Nat
  /-- `Mem::spread`'s word slot (its RCX), the same 24 bytes at `qS(%rsp)`. -/
  qS : Nat := q
  /-- The lookup's cell (`Mem::grow`'s RSI) and `Mem` register. -/
  r : Sym
  mr : Reg64
  /-- The calls' cell: EDX its low half. -/
  rr : Sym
  /-- The register of the store's `linked` flag (its low byte `state == 1`). -/
  lk : Reg64
  /-- The staged error's registers: its first word, its byte `8`. -/
  ra : Reg64
  rb : Reg64
  /-- What the lookup compares the cell's lanes `0`, `8`, `16` with. -/
  e0 : Sym
  e8 : Sym
  e16 : Sym
  /-- The registers every walk of the put keeps. -/
  rs : List Reg64
  /-- The registers only the grow's walks keep (the lookup reads them). -/
  rl : List Reg64
  /-- The registers that hold the `Mem` at the continuations. -/
  rm : List Reg64
  /-- Whether `mr` holds the `Mem` at the lookup's start (else the lookup loads it). -/
  mrPre : Bool := true
  /-- The frame offsets the lookup's walk needs 16-aligned (a slot `o` at `o + 8`). -/
  al : List Nat := []
  /-- Whether the error tail is `E3/ErrExit`'s (`iSt = 8094`, `iE = 8113`), not `.LBB484_1179`'s. -/
  eShape : Bool := false
  /-- The registers the lookup's store sets, with their values at the put's start; the later walks
  keep them to the continuations. -/
  rk : List (Reg64 × Sym) := []
  /-- The registers the continuation `iN`'s leaf loads from frame slots: a register and its slot
  `o` (a `u64` at `o(%rsp)`). -/
  ld : List (Reg64 × Nat) := []
  /-- Whether `mr` holds the `Mem` at the lookup's leaves (`memAt`); else the calls load it (RSI
  from `8(%rsp)`). -/
  mrKept : Bool := true
  /-- The calls' result slot (`Mem::conflict`'s and `Mem::spread`'s `out`): `eo(%rsp)`, its 104
  bytes region `0`'s `[eo + 8, eo + 112)`. -/
  eo : Nat := 144
  /-- Whether the calls' errors go from their returns straight to `tE` (the error exit or a block
  before it), copied to the result (`exitLeafOkAt tE eo lim2`, `iSt = iE = tE`), not through the
  staging cuts. -/
  direct : Bool := false
  /-- The frame scratch the direct error tails write besides the result. -/
  lim2 : List (Nat × Nat × Nat) := []
  /-- Where the direct error tails leave the error at the result: the error exit (`7658`), or a
  block that first frees what the handler holds, then jumps there. -/
  tE : Nat := 7658
  /-- The caller-saved registers the put keeps, `(x, yC, yG)`: `x` copied to the callee-saved `yC`
  before `Mem::conflict`'s and `Mem::spread`'s calls and to `yG` before `Mem::grow`'s, and back
  after them. -/
  sv : List (Reg64 × Reg64 × Reg64) := []

/-- **The lookup's state** of a put. -/
def PutCode.lookS (P : PutCode) : SState :=
  lookSG (if P.mrPre then [(P.mr, .ptr 2 0)] else []) P.r P.al

/-! ## The walks' conditions -/

/-- The cell's state is `2` (written). -/
def stateC : SBool := .cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)

/-- The cell's lane at `o` is `e`. -/
def laneC (o : Nat) (e : Sym) : SBool := .cmp .eq .W64 (.load 6 o 8) e

/-- The `linked` flag's low byte is `1`: the cell was linked. -/
def linkC (lk : Reg64) : SBool := .cmp .eq .W8 (.reg lk) (.lit 1)

/-- Slot `144`'s first word is `-1`: the call's `Ok`. -/
def okC : SBool := okAt 144

/-- The old state is `1` (linked). -/
def state1C : SBool := .cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 1)

/-- The `linked` flag the store leaves (`cmpb $1, %cl; sete`): any high bytes, its low byte
`state == 1`. -/
def lkSymOk : Option Sym → Bool
  | some (.bin .merge .W8 _ (.ite c (.lit 1) (.lit 0))) => c == state1C
  | _ => false

/-! ## The checks -/

/-- `x` is in `l` (`Reg64`'s derived `BEq` is not lawful, so not `List.contains`). -/
def memR (x : Reg64) (l : List Reg64) : Bool := l.any fun y ↦ decide (y = x)

theorem memR_iff {x : Reg64} {l : List Reg64} : memR x l = true ↔ x ∈ l := by
  simp [memR, List.any_eq_true]

/-- The leaf's conditions include `x`. -/
def hasC (cs : List (SBool × Bool)) (x : SBool × Bool) : Bool := decide (x ∈ cs)

/-- The leaf's conditions say `x` false: `(.not x, true)` (a `jne`) or `(x, false)` (a `je` not
taken). -/
def condFalse (cs : List (SBool × Bool)) (x : SBool) : Bool := hasC cs (.not x, true) || hasC cs (x, false)

/-- The leaf's conditions say `x` true: `(.not x, false)` or `(x, true)`. -/
def condTrue (cs : List (SBool × Bool)) (x : SBool) : Bool := hasC cs (.not x, false) || hasC cs (x, true)

/-- The leaf stops at `st`. -/
def isStop (lf : Leaf) (st : Stop) : Bool := decide (lf.stop = st)

/-- The state keeps the registers `rs`. -/
def keepsRegs (rs : List Reg64) (S : SState) : Bool := rs.all fun x ↦ S.reg x == some (.reg x)

/-- A leaf that calls a stop entry (a panic). -/
def stopLeaf (j : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l i => ProverAsm.Runtime.stopEntries.contains l && i == j
  | _ => false

/-- What a lane's comparand may be: a kept register, a literal, a frame word above `R` off
the calls' result (region `0`'s `[eo + 8, eo + 112)`). -/
def laneSymOk (P : PutCode) : Sym → Bool
  | .reg x => memR x (P.rs ++ P.rl)
  | .lit _ => true
  | .load 0 o 8 => decide (8 ≤ o) && (decide (o + 8 ≤ P.eo + 8) || decide (P.eo + 112 ≤ o)) &&
      decide (o + 8 ≤ frameBytes)
  | _ => false

/-- The registers of the `Mem` at a continuation: the `Mem`'s pointer, or `mr` kept since the
walk's start, where `kept` says `mr` holds the `Mem` there. -/
def memRegs (P : PutCode) (kept : Bool) (S : SState) : Bool :=
  P.rm.all fun x ↦ S.reg x == some (.ptr 2 0) ||
    (S.reg x == some (.reg x) && decide (x = P.mr) && kept)

/-- `x` is one of the put's saved caller-saved registers (`sv`). -/
def PutCode.svKey (P : PutCode) (x : Reg64) : Bool := P.sv.any fun t ↦ decide (t.1 = x)

/-- The state keeps the registers `rs`, but `sv`'s, which it restores from their copies (`y t`:
`yC` or `yG`). -/
def keepsRegsSv (P : PutCode) (y : Reg64 × Reg64 × Reg64 → Reg64) (rs : List Reg64)
    (S : SState) : Bool :=
  rs.all fun x ↦ (!P.svKey x && S.reg x == some (.reg x)) ||
    P.sv.any fun t ↦ decide (t.1 = x) && S.reg x == some (.reg (y t))

/-- A return walk's leaf that wrote nothing, RSP `R`, the registers `rs` kept or restored
(`keepsRegsSv`). -/
def quietLeafSv (P : PutCode) (y : Reg64 × Reg64 × Reg64 → Reg64) (rs : List Reg64)
    (S : SState) : Bool :=
  S.mem == [] && S.reg .rsp == some (.ptr 0 8) && keepsRegsSv P y rs S

/-- A call's leaf copies each of `sv`'s registers to its copy `y t`. -/
def savedOk (P : PutCode) (y : Reg64 × Reg64 × Reg64 → Reg64) (S : SState) : Bool :=
  P.sv.all fun t ↦ S.reg (y t) == some (.reg t.1)

/-- The state keeps the registers `rs`, or holds the `Mem`'s pointer in `mr` (the lookup's state
`lookS` sets `mr` to it). -/
def keepsRegsM (mr : Reg64) (rs : List Reg64) (S : SState) : Bool :=
  rs.all fun x ↦ S.reg x == some (.reg x) || (decide (x = mr) && S.reg x == some (.ptr 2 0))

/-- A lookup's leaf that wrote nothing, RSP `R`, the registers `rs` kept (`keepsRegsM`). -/
def quietLeafM (mr : Reg64) (rs : List Reg64) (S : SState) : Bool :=
  S.mem == [] && S.reg .rsp == some (.ptr 0 8) && keepsRegsM mr rs S

/-- A leaf that wrote nothing, RSP `R`, the registers `rs` kept. -/
def quietLeaf (rs : List Reg64) (S : SState) : Bool :=
  S.mem == [] && S.reg .rsp == some (.ptr 0 8) && keepsRegs rs S

/-- At a lookup's leaf, `mr` holds the `Mem`: loaded, or kept from the lookup's start; or the put
does not keep it there (`mrKept`). -/
def memAt (P : PutCode) (S : SState) : Bool :=
  !P.mrKept || S.reg P.mr == some (.ptr 2 0) || (P.mrPre && S.reg P.mr == some (.reg P.mr))

/-- A cell value the calls take: a register every walk keeps, or a frame word or `u32` off the
calls' result. -/
def rrSymOk (P : PutCode) : Sym → Bool
  | .reg x => memR x P.rs
  | .load 0 o n => (decide (n = 8) || decide (n = 4)) && decide (8 ≤ o) &&
      (decide (o + n ≤ P.eo + 8) || decide (P.eo + 112 ≤ o)) && decide (o + n ≤ frameBytes)
  | _ => false

/-- The registers `rk` hold their values (`rk`'s `Sym`s). -/
def rkSet (P : PutCode) (S : SState) : Bool := P.rk.all fun p ↦ S.reg p.1 == some p.2

/-- The registers `rk` kept. -/
def rkKept (P : PutCode) (S : SState) : Bool := keepsRegs (P.rk.map (·.1)) S

/-- The page of the cell `a` (`a >> 16` on 32 bits) below the page table's length (`16` of the
`Mem`). -/
def pageLtC (a : Sym) : SBool :=
  .cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 a) (.lit 16)) (.load 2 16 8)

/-- **The lookup's leaves**: the page's bound's panic, under the page past the table (dead: the
cell is below `used`); another word written in the cell (`iC`, nothing stored, the
registers `rs` kept, the lookup's `rl` free; a lane's test either polarity, `condFalse`); or the
store (`iA`): the word's lanes from the frame's `q`, the state `2`, the count untouched, CL the
old state's `linked`. -/
def lookLeafOk (P : PutCode) (lf : Leaf) : Bool :=
  (stopLeaf P.jP lf &&
    (hasC lf.conds ((pageLtC P.r).not, true) || hasC lf.conds (pageLtC P.r, false))) ||
  (isStop lf (.at P.iC) && hasC lf.conds (.not stateC, false) &&
    ([(0, P.e0), (8, P.e8), (16, P.e16)].any fun oe ↦ condFalse lf.conds (laneC oe.1 oe.2)) &&
    quietLeafM P.mr P.rs lf.S && memAt P lf.S) ||
  (isStop lf (.at P.iA) &&
    (hasC lf.conds (.not stateC, true) ||
      [(0, P.e0), (8, P.e8), (16, P.e16)].all fun oe ↦ condTrue lf.conds (laneC oe.1 oe.2)) &&
    writesWithin lf.S [(6, 0, 24), (6, 28, 29)] &&
    ((List.range 8).all fun i ↦ findWrite 6 (0 + i) lf.S.mem == some (.load 0 (P.q + 8) 8, i)) &&
    ((List.range 8).all fun i ↦ findWrite 6 (8 + i) lf.S.mem == some (.load 0 (P.q + 16) 8, i)) &&
    ((List.range 8).all fun i ↦ findWrite 6 (16 + i) lf.S.mem == some (.load 0 (P.q + 24) 8, i)) &&
    ((List.range 4).all fun i ↦ findWrite 6 (24 + i) lf.S.mem == none) &&
    findWrite 6 28 lf.S.mem == some (.lit 2, 0) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lkSymOk (lf.S.reg P.lk) && keepsRegsM P.mr P.rs lf.S &&
    memAt P lf.S && rkSet P lf.S)

/-- **A call of `Mem::conflict` or `Mem::spread`** (`out`, `self`, `c`, `&v`): the return address
the only write; RDI the result slot `eo(%rsp)`, RSI the `Mem`, EDX `rr`'s low half, RCX the word's
slot `o`, past the result and in the frame; `sv`'s registers copied to their `yC`. -/
def errCallOk (P : PutCode) (hl : Bool) (o : Nat) (S : SState) : Bool :=
  writesWithin S [(0, 0, 8)] && frameFree hl [] [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 0) &&
    S.reg .rdi == some (.ptr 0 ((P.eo + 8 : Nat) : Int)) &&
    (S.reg .rsi == some (.ptr 2 0) || (P.mrKept && S.reg .rsi == some (.reg P.mr))) &&
    (S.reg .rdx == some (.un .trunc .W32 P.rr) || S.reg .rdx == some P.rr) &&
    S.reg .rcx == some (.ptr 0 ((o + 8 : Nat) : Int)) &&
    keepsRegs P.rs S && decide (P.eo + 104 ≤ o) && decide (o + 32 ≤ frameBytes) &&
    savedOk P (·.2.1) S

/-- **`Mem::grow(ma, a)`'s call**: the return address the only write; RDI the `Mem` (`mr`, or
loaded), RSI `r`; `sv`'s registers copied to their `yG`. -/
def growOk (P : PutCode) (hl : Bool) (S : SState) : Bool :=
  writesWithin S [(0, 0, 8)] && frameFree hl [] [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 0) &&
    (S.reg .rdi == some (.ptr 2 0) || (P.mrPre && S.reg .rdi == some (.reg P.mr))) &&
    S.reg .rsi == some P.r && keepsRegs (P.rs ++ P.rl) S && savedOk P (·.2.2) S

/-- **The error staged from slot `144`** (`ErrStaged.of_leaf`): `ra` its first word, `rb` its
byte `8`, its bytes `9` on copied to region `0`'s `o`; only those written. -/
def stagedOk (P : PutCode) (hl : Bool) (o : Nat) (S : SState) : Bool :=
  S.reg P.ra == some (.load 0 152 8) && S.reg P.rb == some (.un (.zext .W8) .W32 (.load 0 160 1)) &&
    copiesAt S.mem 0 o 95 161 && writesWithin S [(0, o, o + 95)] &&
    frameFree hl [] [(0, o, o + 95)] && S.reg .rsp == some (.ptr 0 8)

/-- **The error staged from slot `144` in `E3/ErrExit`'s shape** (`ErrStagedE.of_leaf`): RAX its
first word, RCX its byte `8`, RDX its bytes `9` to `11` (`rdxS`), its bytes `12` on copied to region
`0`'s `o`; only those written. -/
def stagedOkE (hl : Bool) (o : Nat) (S : SState) : Bool :=
  S.reg .rax == some (.load 0 152 8) && S.reg .rcx == some (.un (.zext .W8) .W32 (.load 0 160 1)) &&
    S.reg .rdx == some E3.rdxS && copiesAt S.mem 0 o 92 164 && writesWithin S [(0, o, o + 92)] &&
    frameFree hl [] [(0, o, o + 92)] && S.reg .rsp == some (.ptr 0 8)

/-- The error staged at `o` in the copy's shape (`eShape`); a direct tail's error leaves are checked
by `exitLeafOk` instead (`PutTail`). -/
def stagedAt (P : PutCode) (hl : Bool) (o : Nat) (S : SState) : Bool :=
  if P.direct then true else if P.eShape then stagedOkE hl o S else stagedOk P hl o S

/-- The registers `ld` loaded from their frame slots. -/
def ldOk (P : PutCode) (S : SState) : Bool :=
  P.ld.all fun p ↦ S.reg p.1 == some (.load 0 (p.2 + 8) 8)

/-- **After the store** (`iA`): CL `1`, `Mem::spread`'s call; else the continuation `iN`, the
registers `ld` loaded. -/
def afterLeafOk (P : PutCode) (hl : Bool) (lf : Leaf) : Bool :=
  (isStop lf (.call memSpreadLabel P.jS) &&
    (hasC lf.conds (linkC P.lk, true) || hasC lf.conds (.not (linkC P.lk), false)) && errCallOk P hl P.qS lf.S &&
    lf.S.mem == [⟨0, 0, 8, .retAddr⟩] && rkKept P lf.S) ||
  (isStop lf (.at P.iN) &&
    (hasC lf.conds (linkC P.lk, false) || hasC lf.conds (.not (linkC P.lk), true)) && quietLeaf P.rs lf.S &&
    memRegs P P.mrKept lf.S && rkKept P lf.S && ldOk P lf.S)

/-- **Back from `Mem::conflict`**: its `Ok`, never; else the error staged at `464(%rsp)`, then
`iSt`. -/
def confRetOk (P : PutCode) (hl : Bool) (lf : Leaf) : Bool :=
  (isStop lf (.at P.iCok) &&
    (hasC lf.conds (okAt P.eo, true) || hasC lf.conds (.not (okAt P.eo), false))) ||
  (isStop lf (.at P.iSt) && stagedAt P hl 472 lf.S)

/-- **Back from `Mem::spread`**: its `Ok`, the continuation `iN2` (`mr` holds the `Mem` there if
the call kept it, `mr` in `rs`; `sv`'s registers restored from their `yC`); else the error staged
at `752(%rsp)`, then `iE`. -/
def spreadRetOk (P : PutCode) (hl : Bool) (lf : Leaf) : Bool :=
  (isStop lf (.at P.iN2) &&
    (hasC lf.conds (okAt P.eo, true) || hasC lf.conds (.not (okAt P.eo), false)) &&
    quietLeafSv P (·.2.1) P.rs lf.S && memRegs P (P.mrKept && memR P.mr P.rs) lf.S &&
    rkKept P lf.S) ||
  (isStop lf (.at P.iE) &&
    (hasC lf.conds (okAt P.eo, false) || hasC lf.conds (.not (okAt P.eo), true)) &&
    stagedAt P hl 760 lf.S)

/-- What a value of `rk` may be: a lane's comparand (`laneSymOk`), or its page (`>> 16` of its low
32 bits) or its index in the page (its low 16 bits). -/
def rkSymOk (P : PutCode) : Sym → Bool
  | .bin .shr .W32 (.un .trunc .W32 x) (.lit 16) => laneSymOk P x
  | .un (.zext .W16) .W32 x => laneSymOk P x
  | e => laneSymOk P e

/-- `rk`'s registers callee-saved, its values well formed. -/
def PutCode.rkOk (P : PutCode) : Bool := P.rk.all fun p ↦ calleeSaved p.1 && rkSymOk P p.2

/-- **The calls' result slot**: `144(%rsp)` unless the error tails are direct; its 104 bytes in the
frame past `R`, spills for any `hl` (`frameFree`). -/
def PutCode.resOk (P : PutCode) : Bool :=
  (P.direct || decide (P.eo = 144)) && decide (P.eo + 112 ≤ frameBytes) &&
    frameFree true [] [(0, P.eo + 8, P.eo + 112)] && frameFree false [] [(0, P.eo + 8, P.eo + 112)]

/-- **The put's registers and slot**: the lookup's and the calls' registers kept as they need (`mr`
kept exactly when the lookup takes the `Mem` there, `mrPre`), callee-saved or saved across the
calls (`sv`, their copies callee-saved, `mr` none of them), the aligned offsets `16`-aligned slots
in the frame, the word's slot past the calls' result and in the frame, its lanes' comparands and
`rk` well formed, the result slot (`resOk`). -/
def PutCode.wf (P : PutCode) : Bool :=
  (if P.mrPre then memR P.mr (P.rs ++ P.rl) else !memR P.mr (P.rs ++ P.rl)) &&
    laneSymOk P P.r && rrSymOk P P.rr &&
    P.al.all (fun o ↦ decide (o % 16 = 8) && decide (o ≤ frameBytes)) &&
    decide (P.eo + 104 ≤ P.q) && decide (P.q + 32 ≤ frameBytes) &&
    laneSymOk P P.e0 && laneSymOk P P.e8 && laneSymOk P P.e16 &&
    ((P.rs ++ P.rl).all (fun x ↦ calleeSaved x || P.svKey x) &&
      P.sv.all (fun t ↦ calleeSaved t.2.1 && calleeSaved t.2.2) && !P.svKey P.mr) &&
    !memR P.lk (P.rs ++ P.rl) && P.rkOk && P.resOk

end

end ProverX64V3Clmul.Execute.WalkMem.E2
