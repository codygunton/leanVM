module

public import ProverX64V3Clmul.Trace.Append.Body.Code
public meta import ProverX64V3Clmul.Trace.Append.Body.Code
public import ProverX64V3Clmul.Trace.Append.Body.Pre
public meta import ProverX64V3Clmul.Trace.Append.Body.Pre
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The code of a table's tasks' loop (x86-64)

`RowSet::append` builds each table's tasks with the same Rust loop, which rustc compiled six times: a part's head
(`Tbl.iOut`), a chunk's head with the push's capacity check (`Tbl.iHead`), the call of `grow_one` and its return
(`Tbl.iPost`), a chunk's body (`Tbl.iBody`), the end (`Tbl.iEnd`). The copies differ in the registers and the frame's word
that hold a few values, and in the blocks' order.

`LoopCode t seg` says what the walks of a table's copy do: from each cut, which cuts they reach and what they leave. The
loop's proof (`Tasks`) takes only this. `xor_loopCode` proves it of the `XOR` table's segment by its walks; `mul_loopCode`
(`MulLoop.lean`) and `set_loopCode` (`SetLoop.lean`) of the `MUL` and `SET` tables' segments, by their own walks.
-/

namespace ProverX64V3Clmul.Trace.Append

namespace Tbl

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A chunk's body. -/
def iBody : Tbl → Nat
  | xor => 47 | mul => 35 | kec => 36 | _ => 33

/-- A chunk's head, the push's capacity check. -/
def iHead : Tbl → Nat
  | xor => 60 | mul => 49 | kec => 50 | _ => 47

/-- After `grow_one`. -/
def iPost : Tbl → Nat
  | xor => 65 | mul => 55 | kec => 56 | _ => 53

/-- The cuts of the loop's walks. -/
def cutsT (t : Tbl) : List Nat := [t.iOut, t.iBody, t.iHead, t.iPost, t.iEnd]

/-- The register that holds the chunk's `Vec`. -/
def rVec : Tbl → Reg64
  | kec => .r13 | _ => .r12

/-- The register that holds the part's chunks' end. -/
def rEnd : Tbl → Reg64
  | kec => .r15 | _ => .r13

/-- The register that holds the task's offset in the tasks' buffer, plus 24. -/
def rOff : Tbl → Reg64
  | kec => .r12 | _ => .r15

/-- The frame's word that holds the part's entry. -/
def partSlot : Tbl → Nat
  | kec => 88 | _ => 24

/-- The registers that hold the loop's values at a chunk's head. -/
def loopRegs (t : Tbl) : List Reg64 := [.rax, .rbp, t.rOff, .rbx, .r14, t.rVec, t.rEnd]

/-! ## The walks' start states -/

/-- A part: region 0 the frame, region 1 the part's entry, region 2 the table's chunks' pointer and count in the part's
`RowSet` (from the entry's first word). -/
def outS (t : Tbl) : SState :=
  initRo [1, 2] [176, 24, 16] [(.rsp, .ptr 0 8), (t.rPart, .ptr 1 0)] [] []
    [(.load 1 0 8, 2, -((t.H + 8 : Nat) : Int))]

/-- The chunks' body: region 0 the frame, region 1 the task's 32 bytes, region 2 the chunk's length. -/
def bodyS (t : Tbl) : SState :=
  initRo [2] [176, 32, 8] [(.rsp, .ptr 0 8), (t.rVec, .ptr 2 (-16))] [] []
    [(.bin .add .W64 (.reg .rax) (.reg t.rOff), 1, 24)]

end

end Tbl

namespace Body

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.RawVec (eventGrowOneSym)

@[expose] public section

/-- The chunks' head, and after `grow_one`: the frame. -/
def frameS : SState := init [176] [(.rsp, .ptr 0 8)]

/-! ## What each walk leaves -/

/-- A part's branch: the last. -/
def outL : SBool := .cmp .eq .W64 (.ptr 1 24) (.load 0 136 8)

/-- A part's branch: no chunks. -/
def outZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)

/-- The task's offset in the tasks' buffer, plus 24: `32 n | 24`, RBP the task's index `n`. -/
def offSym : Sym := .bin .or .W64 (.bin .shl .W64 (.reg .rbp) (.lit 5)) (.lit 24)

/-- The part's chunks' end: its chunks' pointer plus 24 times their count. -/
def endSym : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 8 8)
    (.bin .mul .W64 (.load 2 8 8) (.lit 2))) (.lit 8))

/-- A part's state after each leaf: only the frame written, RSP the frame, the part's word written;
the tasks' `Vec`, `end`, the parts' end, the TLS address, the `RowSet`, the parts' count and, but for
`KECCAK` (whose part's word it is), the parts left. -/
abbrev OutPost (t : Tbl) (S' : SState) : Prop :=
  writesIn [0] S' = true ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (t.partSlot + 8 + i) S'.mem = some (.ptr 1 0, i)) ∧
    (∀ o ∈ [56, 64, 72, 16, 128, 8, 80, 152], ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = none) ∧
    (t ≠ .kec → ∀ i < 8, findWrite 0 (88 + 8 + i) S'.mem = none)

/-- A chunk's head's branch: room in the tasks' `Vec`. -/
def headC : SBool := .not (.cmp .eq .W64 (.reg .rbp) (.load 0 64 8))

/-- A chunk's body's branch: the part's last chunk. -/
def bodyA (t : Tbl) : SBool := .cmp .eq .W64 (.ptr 2 8) (.reg t.rEnd)

/-- A chunk's body's branch: the last part. -/
def bodyB (t : Tbl) : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.lit 24) (.load 0 (t.partSlot + 8) 8)) (.load 0 136 8)

/-- A chunk's body's state after each leaf: the frame and the task written, RSP the frame; `end`
advanced by the chunk's rows, the count by one; the task the chunk's `Vec`, the part's offsets and
their count, `end`; the rest of the frame left. -/
abbrev BodyPost (t : Tbl) (S' : SState) : Prop :=
  writesIn [0, 1] S' = true ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (24 + i) S'.mem = some (.bin .add .W64 (.load 2 0 8) (.load 0 24 8), i)) ∧
    (∀ i < 8, findWrite 0 (80 + i) S'.mem = some (.bin .add .W64 (.reg .rbp) (.lit 1), i)) ∧
    (∀ o ∈ [56, 64, 128, t.partSlot, 8, 80, 88, 152], ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = none) ∧
    (∀ i < 8, findWrite 1 (0 + i) S'.mem = some (.ptr 2 (-16), i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) S'.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) S'.mem = some (.load 0 24 8, i))

/-- **What a table's copy of the loop does**, its code `seg`: each walk from a cut, with its ends' conditions, stops and
states.
- `out`, a part's head: no chunks and the last part, to the end; no chunks, to the next part; else to its first chunk's head;
- `head`, a chunk's head: room in the tasks' `Vec`, to the body, nothing written; full, to `grow_one`'s call on the `Vec`
  (RDI `F + 56`), only the frame written, its words left, the registers but RAX kept;
- `post`, after `grow_one`: to the body, RAX the tasks' buffer, the other registers kept;
- `body`, a chunk's body: the part's last chunk and the last part, to the end; the part's last chunk, to the next part; else
  to the next chunk's head. -/
structure LoopCode (t : Tbl) (seg : List Directive) : Prop where
  out : ∃ L0 L1 L2 : Leaf, run seg (jumpTable seg) t.cutsT t.iOut t.outS = some [L0, L1, L2] ∧
    (L0.conds = [(outL, true), (outZ, true)] ∧ L0.stop = .at t.iEnd ∧ OutPost t L0.S) ∧
    (L1.conds = [(outL, false), (outZ, true)] ∧ L1.stop = .at t.iOut ∧ OutPost t L1.S ∧
      L1.S.reg .rax = some (.reg .rax) ∧ L1.S.reg .rbp = some (.reg .rbp) ∧ L1.S.reg t.rPart = some (.ptr 1 24)) ∧
    L2.conds = [(outZ, false)] ∧ L2.stop = .at t.iHead ∧ OutPost t L2.S ∧
      L2.S.reg .rax = some (.reg .rax) ∧ L2.S.reg .rbp = some (.reg .rbp) ∧
      L2.S.reg t.rOff = some offSym ∧ L2.S.reg .rbx = some (.load 1 8 8) ∧
      L2.S.reg .r14 = some (.load 1 16 8) ∧ L2.S.reg t.rVec = some (.load 2 0 8) ∧ L2.S.reg t.rEnd = some endSym
  head : ∃ L0 L1 : Leaf, run seg (jumpTable seg) t.cutsT t.iHead frameS = some [L0, L1] ∧
    (L0.conds = [(headC, true)] ∧ L0.stop = .at t.iBody ∧ L0.S.mem = [] ∧
      L0.S.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ t.loopRegs, L0.S.reg r = some (.reg r)) ∧
    L1.conds = [(headC, false)] ∧ L1.stop = .call eventGrowOneSym t.iPost ∧
      writesIn [0] L1.S = true ∧ L1.S.reg .rsp = some (.ptr 0 0) ∧ L1.S.reg .rdi = some (.ptr 0 64) ∧
      (∀ o ∈ [56, 64, 72, 16, 128, 8, 80, t.partSlot, 88, 152], ∀ i < 8, findWrite 0 (o + 8 + i) L1.S.mem = none) ∧
      ∀ r ∈ t.loopRegs.tail, L1.S.reg r = some (.reg r)
  post : ∃ L : Leaf, run seg (jumpTable seg) t.cutsT t.iPost frameS = some [L] ∧
    L.stop = .at t.iBody ∧ L.S.mem = [] ∧ L.S.reg .rsp = some (.ptr 0 8) ∧
      L.S.reg .rax = some (.load 0 72 8) ∧ ∀ r ∈ t.loopRegs.tail, L.S.reg r = some (.reg r)
  body : ∃ L0 L1 L2 : Leaf, run seg (jumpTable seg) t.cutsT t.iBody t.bodyS = some [L0, L1, L2] ∧
    (L0.conds = [(bodyB t, true), (bodyA t, true)] ∧ L0.stop = .at t.iEnd ∧ BodyPost t L0.S) ∧
    (L1.conds = [(bodyB t, false), (bodyA t, true)] ∧ L1.stop = .at t.iOut ∧ BodyPost t L1.S ∧
      L1.S.reg .rax = some (.reg .rax) ∧ L1.S.reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1)) ∧
      L1.S.reg t.rPart = some (.bin .add .W64 (.lit 24) (.load 0 (t.partSlot + 8) 8))) ∧
    L2.conds = [(bodyA t, false)] ∧ L2.stop = .at t.iHead ∧ BodyPost t L2.S ∧
      L2.S.reg .rax = some (.reg .rax) ∧ L2.S.reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1)) ∧
      L2.S.reg t.rOff = some (.bin .add .W64 (.lit 32) (.reg t.rOff)) ∧
      L2.S.reg .rbx = some (.reg .rbx) ∧ L2.S.reg .r14 = some (.reg .r14) ∧
      L2.S.reg t.rVec = some (.ptr 2 8) ∧ L2.S.reg t.rEnd = some (.reg t.rEnd)

end

/-! ## The `XOR` table's walks -/

set_option Elab.async false

sym_walk xorOutW := run xorTSeg (jumpTable xorTSeg) Tbl.xor.cutsT Tbl.xor.iOut Tbl.xor.outS
sym_walk xorHeadW := run xorTSeg (jumpTable xorTSeg) Tbl.xor.cutsT Tbl.xor.iHead frameS
sym_walk xorPostW := run xorTSeg (jumpTable xorTSeg) Tbl.xor.cutsT Tbl.xor.iPost frameS
sym_walk xorBodyW := run xorTSeg (jumpTable xorTSeg) Tbl.xor.cutsT Tbl.xor.iBody Tbl.xor.bodyS

/-- Each fact of a walk's end by `rfl` or by `decide`: `rfl` first, as `decide` compares a long label character by
character. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

/-- **The `XOR` table's tasks' loop.** -/
public theorem xor_loopCode : LoopCode .xor xorTSeg where
  out := ⟨_, _, _, xorOutW, by leaf_facts⟩
  head := ⟨_, _, xorHeadW, by leaf_facts⟩
  post := ⟨_, xorPostW, by leaf_facts⟩
  body := ⟨_, _, _, xorBodyW, by leaf_facts⟩

end Body

end ProverX64V3Clmul.Trace.Append
