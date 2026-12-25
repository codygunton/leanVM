module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), the read loop: the cuts

One iteration of the read loop, from its head `.LBB520_203` (directive 1253) at `j`, reads the
cell `t = b + j` by an inlined `Segment::observe` and sets bit `j` of the word if the cell's word
is not zero, then goes back to the head at `j + 1` or, after the last bit, to the word's end
(`.LBB520_187`, 1106). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `1253` (`head`): RBX `j`, R13 and R14 the word's halves; `1256` (`own1`): RSI `t`, the own
  ranges' tests; a cell not own at `1286` (`ovC`), `Segment::over` back at 1288 (`overR`); an own
  cell of the second range at `1290` (`.LBB520_209`, `pgA`);
- `1267` (`pgO`), `1270` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1299` (`pg2`): an own cell of the second range, its page's slot; `1300` (`.LBB520_211`, `cell`):
  the slot's cell (from `pg2`, or from `overR`), R12B the not-own flag, `t` at `160(%rsp)`;
- `1326` (`ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `1333`
  (`gret`); `1334` (`.LBB520_219`, `evR`): the events' `Vec` with room; `1338` (`evS`): the new
  event's slot;
- `1234` (`.LBB520_202`, `obs`): the observe done, the word's lanes in RBP, RDX, RSI; from there
  bit `j` set, the head at `j + 1` (1253) or the word's end (`.LBB520_187`, 1106).

`PutKit`'s convention: region 0 the frame from `R - 8` (ghost 17), region 1 the segment (20);
`33` the cell `t`, `34` the not-own flag, `36`, `37` the cell's offset in its page and the page's
index, `38`, `39` the events' length and pointer, `40` to `43` the own ranges, `45`, `46` the page
table and its length; `21`, `22`, `23` the page's slot, the cell, the new event (region 2); the
word's lanes `24`, `25`, `26`; the first range's page's pointer (48). The loop's (`PCtx.ex`): `j`
(50), `nbits` (51), the bits' base `b` (52), the word's halves (53, 54).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- Where an iteration writes: a callee's return slot, `t` at `160(%rsp)`, the word's lanes at
`144(%rsp)` and `504(%rsp)`; the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 152, 160), (0, 168, 176), (0, 512, 520), (1, 0, 272)]

/-- The frame ranges an iteration writes, offsets from `R`. -/
def iterRs : List (Nat × Nat) := [(144, 8), (160, 8), (504, 8)]

/-- A born region 2 of 32 bytes (the slot's cell, the new event), dirty whole. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The loop's words: the segment (`0(%rsp)`), `nbits` (`24`, ghost 51), the bits' base (`48`,
ghost 52). -/
def loopWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 51⟩, ⟨0, 56, 8, .var 52⟩]

/-- The loop's registers: RBX `j`, R13 and R14 the word's halves. -/
def loopRegs : List (Reg64 × Sym) := [(.rbx, .var 50), (.r13, .var 53), (.r14, .var 54)]

/-- The segment's words the own test reads: the own ranges, the page table's slice. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- `t` at `160(%rsp)`. -/
def tW : Write := ⟨0, 168, 8, .var 33⟩

/-- The word's third lane at `144(%rsp)`, its second at `504(%rsp)`. -/
def l2W : Write := ⟨0, 152, 8, .var 26⟩
def l1W : Write := ⟨0, 512, 8, .var 25⟩

/-- `.LBB520_203`, the head at `j`. -/
def head : Cut2 := mkCut 1253 rs ((.rsp, .ptr 0 8) :: loopRegs) (loopWords ++ segWords)

/-- Directive 1256, RSI the cell `t`: the own tests. -/
def own1 : Cut2 :=
  mkCut 1256 rs ((.rsp, .ptr 0 8) :: (.rsi, .var 33) :: loopRegs) (loopWords ++ segWords)

/-- The registers after the second own range's test: RSI `t`, RDI the segment, R12B the not-own
flag (ghost 34). -/
def flagRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rsi, .var 33), (.rdi, .ptr 1 0), (.r12, .var 34)] ++ loopRegs

/-- Directive 1286, a cell not own: `t` at `160(%rsp)`; `Segment::over` returns to 1288. -/
def ovC : Cut2 := mkCut 1286 rs flagRegs (loopWords ++ tW :: segWords) (ret := 1288)

/-- `.LBB520_209`, an own cell of the second range: `t` at `160(%rsp)`. -/
def pgA : Cut2 := mkCut 1290 rs flagRegs (loopWords ++ tW :: segWords)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 1267, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 1267 (rs ++ [(21, 8)])
    ([(.rsp, .ptr 0 8), (.rsi, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] ++ loopRegs) (loopWords ++ segWords) [(slotSym, 2, 0)]
    (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 1270, the first range's own cell (region 2, ghost 22, born): RAX the page's
pointer, RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 1270 (rs ++ [(22, 32)])
    ([(.rsp, .ptr 0 8), (.rsi, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)] ++
      loopRegs) (loopWords ++ segWords) [(cellOSym, 2, 0)] (born := [2])
    (dirty := dirtyRs ++ cellDirty)

/-- Directive 1299, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, R12B the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1299 (rs ++ [(21, 8)])
    ([(.rsp, .ptr 0 8), (.rsi, .var 33), (.r12, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] ++ loopRegs) (loopWords ++ tW :: segWords)
    [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1288, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1288 (rs ++ [(22, 32)]) ([(.rsp, .ptr 0 8), (.r12, .var 34), (.rax, .ptr 2 0)] ++ loopRegs)
    (loopWords ++ [tW]) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_211`, the slot's cell (region 2, ghost 22, at RAX, born); R12B the not-own flag. -/
def cell : Cut2 :=
  mkCut 1300 (rs ++ [(22, 32)]) ([(.rsp, .ptr 0 8), (.r12, .var 34), (.rax, .ptr 2 0)] ++ loopRegs)
    (loopWords ++ [tW]) (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1326, the event `Unwritten(t)`: RBP the word's first lane, its second at
`504(%rsp)`, its third at `144(%rsp)`; `grow_one<Event>` returns to 1333. -/
def ev : Cut2 :=
  mkCut 1326 rs ([(.rsp, .ptr 0 8), (.rbp, .var 24)] ++ loopRegs) (loopWords ++ [tW, l2W, l1W])
    (ret := 1333)

/-- Directive 1333, back from `grow_one<Event>`: R12 the events' length (ghost 38). -/
def gret : Cut2 :=
  mkCut 1333 rs ([(.rsp, .ptr 0 8), (.rbp, .var 24), (.r12, .var 38)] ++ loopRegs)
    (loopWords ++ [tW, l2W, l1W])

/-- `.LBB520_219`, the events' `Vec` with room: RSI the segment, R12 the length. -/
def evR : Cut2 :=
  mkCut 1334 rs ([(.rsp, .ptr 0 8), (.rbp, .var 24), (.r12, .var 38), (.rsi, .ptr 1 0)] ++ loopRegs)
    (loopWords ++ [tW, l2W, l1W])

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 1338, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`. -/
def evS : Cut2 :=
  mkCut 1338 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.rbp, .var 24), (.r12, .var 38), (.rsi, .ptr 1 0), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5))] ++ loopRegs) (loopWords ++ [tW, l2W, l1W])
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_202`, the observe done: the word's lanes in RBP, RDX, RSI. -/
def obs : Cut2 :=
  mkCut 1234 rs ([(.rsp, .ptr 0 8), (.rbp, .var 24), (.rdx, .var 25), (.rsi, .var 26)] ++ loopRegs)
    loopWords

/-- The jumps of the iteration (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1252, 1106), (1258, 1277), (1260, 1277), (1264, 9665), (1274, 1234), (1275, 1348),
    (1285, 1290), (1288, 1300), (1294, 9665), (1307, 1321), (1309, 1232), (1311, 1346),
    (1315, 1324), (1319, 1228), (1320, 1324), (1323, 1232), (1329, 1334), (1345, 1234),
    (1351, 1234)]

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body
