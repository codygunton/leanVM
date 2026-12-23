module

public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2

/-!
# `heap_base::<Segment>` (x86-64): the cuts and the walks' states

`heap_base::<Segment>(out, self, cell, what)` (`execute.rs:744`,
`ProverX64V3Clmul.Execute.SegmentsSegment2.code`) is run by walks of the symbolic executor from cut
to cut (directive indices of `code`):

- `0`: the entry: six pushes, `sub $24, %rsp`; the cell in `own.0` (`224`, `228` of the segment)
  read in place (`.LBB538_2` at `34` otherwise): the page's bound (`80`), its pointer (`72`), the
  cell's 32 bytes; a linked cell abandons (`264`); to `99` or `114`;
- `34` (`.LBB538_2`): `what` saved; the cell in `own.1` (`232`, `236`) read in place, else
  `Segment::over` (back at `48`);
- `48`: the overlay's cell at RAX: an unwritten one, or a linked one not in `next` (`240`, `244`), is
  an event at `84` (`grow_one<Event>` from `234` when full, back at `238`), a linked one in `next`
  abandons;
- `84` (`.LBB538_16`): `Event::Unwritten(cell)` pushed (`8`, `16` of the segment);
- `99` (`.LBB538_22`): the word not in `K`: `NotInK`, the return;
- `114` (`.LBB538_23`): the shared index's probe (the `GPow` at `184`): the home slot's tag, the
  slots from `139` (`.LBB538_27`); a hit returns `Ok` or `NotAGPower`;
- `150` (`.LBB538_30`): the cache (`192` of the segment) when it has items: its probe's groups from
  `164` (`.LBB538_32`), a group's matching bytes from `171` (`.LBB538_38`); a hit returns;
- `193` (`.LBB538_41`): `GPow::find` (back at `197`); `Some` the cache's insert (back at `204`); the
  return of `Ok` or `NotAGPower`.

Region 0 is the frame: the 88 bytes from 80 below the entry's RSP (a callee's return address at
0, the 24 bytes of locals at 8, the six pushes at 32, the return address at 80), so that frame
offset `o` of the code is region offset `o + 8`. Region 1 is the segment (272 bytes, R12 in the
body), region 2 the result (72 bytes, R14 in the body).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 88

/-- XMM0 to XMM3 as their atoms. -/
def xL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- `S` with XMM0 to XMM3 their atoms. -/
def withX (S : SState) : SState :=
  (((S.setVReg .mm0 (xL .mm0)).setVReg .mm1 (xL .mm1)).setVReg .mm2 (xL .mm2)).setVReg .mm3
    (xL .mm3)

/-- RSP at frame offset `0`, R12 the segment, R14 the result. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.r14, .ptr 2 0)]

/-- A state of the body: the frame, the segment, the result and the regions `ex` (`ro` of them
read-only), the registers `k` known, the aliases `al`. -/
def bodyS (ro ex : List Nat) (k : List (Reg64 × Sym) := []) (al : List (Sym × Nat × Int) := []) :
    SState :=
  initRo ro ([frameBytes, 272, 72] ++ ex) (k ++ body) [] [] al

/-- At the entry: the frame (RSP at its offset 80), the segment (RSI), the result (RDI). -/
def entS : SState :=
  initRo [] [frameBytes, 272, 72] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]

/-- The frame, the segment and the result. -/
def plainS : SState := bodyS [] []

/-- A page's pointer at `RB + 8 RI` (`(%RB,%RI,8)`, region 3, read-only). -/
def pageS (rb ri : Reg64) : SState :=
  bodyS [3] [8] [] [(mkAdd64 (.reg rb) (.bin .mul .W64 (.reg ri) (.lit 8)), 3, 0)]

/-- `own.0`'s cell at `RAX + RCX` (region 3, read-only). -/
def cell0S : SState := bodyS [3] [32] [] [(mkAdd64 (.reg .rax) (.reg .rcx), 3, 0)]

/-- The cell at RAX (region 3, read-only): `own.1`'s in place, or `Segment::over`'s. -/
def cellS : SState := bodyS [3] [32] [(.rax, .ptr 3 0)]

/-- The event's element at `8(seg) + (R15 << 5)` (region 3). -/
def evA : Sym := mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.reg .r15) (.lit 5))

/-- The event's push: its element (region 3). -/
def pushS : SState := bodyS [] [32] [] [(evA, 3, 0)]

/-- The index's probe: the `GPow` (region 3, at `184` of the segment, read-only). -/
def gpowS : SState := bodyS [3] [648] [] [(.load 1 184 8, 3, 0)]

/-- The home slot's tag byte at `RSI + RAX` (region 4, read-only), the `GPow` at RDI (region 3,
read-only). -/
def tagS : SState :=
  bodyS [3, 4] [648, 1] [] [(.reg .rdi, 3, 0), (mkAdd64 (.reg .rsi) (.reg .rax), 4, 0)]

/-- The index's slot RAX at `RSI + (RAX << 4)` (region 3, read-only). -/
def loopS : SState :=
  bodyS [3] [16] [] [(mkAdd64 (.reg .rsi) (.bin .shl .W64 (.reg .rax) (.lit 4)), 3, 0)]

/-- A group of the cache's probe at `RCX + (RAX & RDX)` (region 3, read-only). -/
def grpS : SState :=
  withX (bodyS [3] [16] [] [(mkAdd64 (.reg .rcx) (.bin .and .W64 (.reg .rax) (.reg .rdx)), 3, 0)])

/-- The bucket of the lowest matching byte, its end R9 (`RCX - ((RAX + tzcnt R8) & RDX) << 4`). -/
def r9S : Sym :=
  .bin .sub .W64 (.reg .rcx)
    (.bin .shl .W64 (.bin .and .W64 (.bin .add .W64 (.reg .rax) (.un .ctz .W32 (.reg .r8)))
      (.reg .rdx)) (.lit 4))

/-- A matching byte: its bucket (region 3, read-only), 16 below R9. -/
def bitS : SState := withX (bodyS [3] [16] [] [(r9S, 3, 16)])

/-- After the cache's insert (`204`): the frame, the segment and the result, RSP at the frame's
offset `8`, R14 the result (R12 the cache, `192` of the segment). -/
def insS : SState := initRo [] [frameBytes, 272, 72] [(.rsp, .ptr 0 8), (.r14, .ptr 2 0)]

/-- A panic's block: RSP 8 above region 0's base (16 bytes, the callee's return address). -/
def panicS : SState := init [16] [(.rsp, .ptr 0 8)]

/-- **A return's state**: RSP past the return address (frame offset `88`), the six pushes popped
(frame offsets `32` to `72`), writes only in the result's 72 bytes (region 2). -/
def retOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 88) && S.reg .rbx == some (.load 0 32 8) &&
    S.reg .r12 == some (.load 0 40 8) && S.reg .r13 == some (.load 0 48 8) &&
    S.reg .r14 == some (.load 0 56 8) && S.reg .r15 == some (.load 0 64 8) &&
    S.reg .rbp == some (.load 0 72 8) && S.mem.all fun w ↦ w.r == 2 && w.off + w.n ≤ 72

/-- **A call's state**: RSP at the frame's base, R14 the result, writes only in
the return address's 8 bytes (frame offset `0`). -/
def callOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .r14 == some (.ptr 2 0) &&
    S.mem.all fun w ↦ w.r == 0 && w.off + w.n ≤ 8

/-- **A state after the entry's pushes**: RSP at the frame's offset `8`, R12 the segment, R14 the
result, writes only the pushes (frame offsets `32` to `80`), each pushed register in its slot
(`pushed`: `y.1` below the entry's RSP, frame offset `80 - y.1`). -/
def pushOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .r12 == some (.ptr 1 0) &&
    S.reg .r14 == some (.ptr 2 0) &&
    S.mem.all (fun w ↦ w.r == 0 && 32 ≤ w.off && w.off + w.n ≤ 80) &&
    [(8, Reg64.rbp), (16, .r15), (24, .r14), (32, .r13), (40, .r12), (48, .rbx)].all fun y ↦
      (List.range 8).all fun i ↦ findWrite 0 (80 - y.1 + i) S.mem == some (.reg y.2, i)

/-- **A quiet step in the body**: RSP at the frame's offset `8`, R14 the result, writes only the
frame below the pushes (frame offsets below `32`). -/
def quietOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .r14 == some (.ptr 2 0) &&
    S.mem.all (fun w ↦ w.r == 0 && w.off + w.n ≤ 32)

/-- The walks' cuts. -/
def cuts : List Nat :=
  [21, 24, 34, 47, 59, 60, 84, 99, 114, 131, 139, 150, 164, 171, 193, 237, 240, 245, 249]

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
