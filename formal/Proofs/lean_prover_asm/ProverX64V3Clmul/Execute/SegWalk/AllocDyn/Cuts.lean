module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `AllocDyn` handler (x86-64): the cuts

From the handler's entry `.LBB520_87` (directive 557) to `g_log_below`'s copy (`GLog.allocDyn`,
3305), whose join is the allocation path (4242), and to the handler's error exit `.LBB520_794`
(9896). The handler reads the hint (`ptr` to `48(%rsp)`, `size`), the cell `t = fp + size` in R12
(`OutOfMemory` past `MAX_CELLS`), its word by an inlined `Segment::observe` (`GetKit`) into RBX,
R14, R13, then `in_k` (`NotInK` unless R14 and R13 are zero). Each fault goes through
`ExecError::new` (its result at `528`, `192` or `848(%rsp)`) and its copy at `848(%rsp)` to 9896,
the error's first 12 bytes in RAX and R12D. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `entry` | 557 | RDI the hint (region 2), R10 the segment |
| `afterErr1` | 1195 | after `ExecError::new` of `OutOfMemory` (result at `528(%rsp)`) |
| `own1` | 564 | R12 the cell `t`, the first own range's test |
| `pgO` | 573 | the first range's own cell: its page's slot (region 2, ghost 21) |
| `cellO` | 576 | its cell (region 2, ghost 22, born); RAX the page's pointer (ghost 48) |
| `pg2` | 3231 | the second range's own cell: its page's slot |
| `overR` | 1593 | back from `Segment::over`: RAX its cell |
| `cell` | 3232 | `.LBB520_565`, the slot's cell (region 2, born); BPL the not-own flag |
| `ev` | 3256 | `.LBB520_572`, the event `Unwritten(t)`; `grow_one<Event>` returns to 3264 |
| `evR` | 3264 | `.LBB520_574`, the events' `Vec` with room: RBP the length (ghost 38) |
| `evS` | 3269 | the new event's 32 bytes (region 2, ghost 23, born) |
| `obs` | 3273 | `.LBB520_575`, the observe done: the word in RBX, R14, R13 (ghosts 24 to 26) |
| `afterErr2` | 3290 | after `ExecError::new` of `NotInK` (result at `192(%rsp)`) |
| `glog` | 3305 | `.LBB520_606`, `g_log_below`'s copy: RBX the key |
| `miss` | 4225 | `.LBB520_792`, the copy's miss: `NotAGPower(x)` |
| `afterErr3` | 4237 | after `ExecError::new` of `NotAGPower` (result at `848(%rsp)`) |
| `exitDyn` | 9896 | `.LBB520_794`, the error exit |

The bounds panic is `.LBB520_898` (9665). An `Ok` niche (`-1`) from `ExecError::new` would jump to
4242; its postcondition excludes it.

`GetKit`'s (`PutKit`'s) convention: region 0 the frame from `R - 8` (ghost 17), region 1 the
segment (ghost 20); `33` the cell `t`, `34` the not-own flag, `36`, `37` the cell's offset in its
page and the page's index, `38`, `39` the events' length and pointer, `40` to `43` the own ranges,
`45`, `46` the page table and its length; `21`, `22`, `23` the page's slot, the cell, the new event
(region 2); `24` to `26` the word read. The handler's own (`ObsKit`'s, from `50`): the hint `q` (`50`), `fp`
(`55`), the program (`56`), the pc (`57`), the next segment's first frame (`58`, `59`), the hint's
fields `ptr` (`60`) and `size` (`61`); the page's pointer on the first range's path (`48`);
`ExecError::new`'s result's words (`62`, `63`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The hint's fields (`ObsKit.hintWords`): `ptr` (`4`, ghost 60), `size` (`8`, ghost 61). -/
def fs (ptr size : Nat) : List (Nat × Nat × Nat) := [(4, 4, ptr), (8, 4, size)]

/-- The loop's locals: the segment (`0(%rsp)`), `fp` (`64`), the program (`128`, `88`), the pc
(`136`, `12`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩, ⟨0, 144, 4, .var 57⟩,
    ⟨0, 96, 8, .var 56⟩, ⟨0, 20, 4, .var 57⟩]

/-- `ptr` at `48(%rsp)`, from the entry on. -/
def ptrW : Write := ⟨0, 56, 4, .un (.bytes 0 4) .W64 (.var 60)⟩

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- Where the handler writes before 4242: a callee's return slot, `ptr` at `48`, the error at
`192`, the fault and the result at `528`, the error's copy at `848`, the fault at `1536`, the
segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 60), (0, 200, 304), (0, 536, 640), (0, 856, 960), (0, 1544, 1592),
    (1, 0, 272)]

/-- A born region's dirty range: all of it. -/
def bornDirty (r : List (Nat × Nat)) (j : Nat) : Nat × Nat × Nat := (j, 0, ((r[j]?).map (·.2)).getD 0)

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  dirty := dirtyRs ++ born.map (bornDirty r)
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts up to the slot's cell: the frame's, `ptr`, the segment's. -/
def words : List Write := frameWords ++ ptrW :: segWords

/-- The words of the cuts after a call on the segment: the frame's, `ptr`. -/
def wordsF : List Write := frameWords ++ [ptrW]

/-- The word read, in RBX, R14, R13. -/
def wordR : List (Reg64 × Sym) := [(.rbx, .var 24), (.r14, .var 25), (.r13, .var 26)]

/-- `.LBB520_87`, the handler's entry (`ObsKit.EntryShape`): RDI the hint, R10 the segment;
`ExecError::new` of `OutOfMemory` returns at 1195. -/
def entry : Cut2 where
  i := 557
  rs := ObsKit.rsH 16
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0), (.r15, .var 15)]
  words := ObsKit.frameWords ++ ObsKit.segWords ++ ObsKit.hintWords (fs 0 0)
  dirty := dirtyRs
  ro := [2]
  ret := 1195

/-- After `ExecError::new` of `OutOfMemory`, its result at `528(%rsp)` (none of its words stated,
so that the leaf's copy to `848(%rsp)` and its registers read the frame's bytes). -/
def afterErr1 : Cut2 := mkCut 1195 rs [(.rsp, .ptr 0 8)] frameWords

/-- Directive 564: R12 the cell `t`, R10 the segment. -/
def own1 : Cut2 := mkCut 564 rs [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33)] words
  (ret := 1593)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 573, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX the page table. -/
def pgO : Cut2 :=
  mkCut 573 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rax, .var 37), (.rcx, .var 45)]
    words [(slotSym, 2, 0)] (ro := [2])

/-- The cell's offset in its page, `32 (t % 2^16)`, as the code forms it from R12. -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 33)) (.lit 5)

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := .bin .add .W64 (.var 48) offS

/-- Directive 576, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer,
RCX the cell's offset in its page (`offS`). -/
def cellO : Cut2 :=
  mkCut 576 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rax, .var 48), (.rcx, offS)]
    words [(cellOSym, 2, 0)] (born := [2])

/-- Directive 3231, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 3231 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .var 33), (.rbp, .var 34), (.rax, .var 36),
      (.rcx, .var 37), (.rdx, .var 45)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1593, back from `Segment::over`: RAX its cell (region 2, ghost 22, born). -/
def overR : Cut2 :=
  mkCut 1593 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    wordsF (born := [2])

/-- `.LBB520_565`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 3232 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    wordsF (born := [2])

/-- `.LBB520_572`, the event `Unwritten(t)`; `grow_one<Event>` returns to 3264. -/
def ev : Cut2 := mkCut 3256 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ wordR) wordsF (ret := 3264)

/-- `.LBB520_574`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 3264 rs ([(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 38)] ++ wordR) wordsF

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 3269, the new event's 32 bytes (region 2, ghost 23, born, not yet written): RAX the
events' pointer, RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  { mkCut 3269 (rs ++ [(23, 32)])
      ([(.rsp, .ptr 0 8), (.r12, .var 33), (.rbp, .var 38), (.rax, .var 39),
        (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ wordR) wordsF
      [(evSym, 2, 0)] (born := [2]) with dirty := dirtyRs }

/-- `.LBB520_575`, the observe done: the word in RBX, R14, R13; `ExecError::new` of `NotInK`
returns at 3290. -/
def obs : Cut2 := mkCut 3273 rs ([(.rsp, .ptr 0 8), (.r12, .var 33)] ++ wordR) wordsF (ret := 3290)

/-- After `ExecError::new` of `NotInK`, its result at `192(%rsp)` (`afterErr1`'s convention). -/
def afterErr2 : Cut2 := mkCut 3290 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_606`, `g_log_below`'s copy (`GLog.allocDyn`): RBX the key. -/
def glog : Cut2 := mkCut 3305 rs ([(.rsp, .ptr 0 8)] ++ wordR) wordsF

/-- `.LBB520_792`, the copy's miss (the key in RBX, which the fault takes, not stated: the cut is
entered from `g_log_below`'s contract); `ExecError::new` of `NotAGPower` returns at 4237. -/
def miss : Cut2 := mkCut 4225 rs [(.rsp, .ptr 0 8)] frameWords (ret := 4237)

/-- After `ExecError::new` of `NotAGPower`, its result at `848(%rsp)` (`afterErr1`'s convention). -/
def afterErr3 : Cut2 := mkCut 4237 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_794`, the error exit: the error at `848(%rsp)`, its first 12 bytes in RAX and R12D
(the leaf's). -/
def exitDyn : Cut2 := mkCut 9896 rs [(.rsp, .ptr 0 8)] frameWords

/-- The bounds panic. -/
def panicI : Nat := 9665

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(563, 1187), (565, 1581), (567, 1581), (571, 9665), (580, 3249), (581, 3273), (1208, 4242),
    (1209, 9896), (1588, 3223), (1593, 3232), (3227, 9665), (3238, 3253), (3240, 3273),
    (3242, 3249), (3245, 3256), (3248, 3256), (3252, 3273), (3255, 3273), (3260, 3264),
    (3276, 3305), (3303, 4242), (3304, 9896), (4224, 4242), (4240, 9896)]

end

end ProverX64V3Clmul.Execute.SegWalk.AllocDyn
