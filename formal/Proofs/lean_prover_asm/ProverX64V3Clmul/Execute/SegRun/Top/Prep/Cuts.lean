module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence

/-!
# `segments::run`'s dispatch's preparation (x86-64): the cuts of part (b)

Part (b) goes from `Ready` (directive `1873`, `.LBB485_256`) to `Launch` (`2006`), `segments.rs:292-298`:

- `1873`: `p.own(bounds[0], bounds[segs])` (`Prediction::own`, its `[u32; 4]` result at body `1024`),
  returning to `1880`;
- `1880`: `par_lo` (`Option<u32>`, at body `768`); the pages' pointers copied (`m.page_ptrs()`): with
  pages (`[Mem + 16]`), `__rust_alloc(8 pages, 8)` returning to `1932`, else the dangling `8` (`1942`);
- `1932`: a null result is the stop `5076` (`handle_error`); else `memcpy(A, [Mem + 8], 8 pages)`,
  returning to `1939`, then `1942`;
- `1942`: the pages' `Vec` at body `776` (capacity, pointer, length), `GPow::new(0)` into body `1024`,
  returning to `1949`;
- `1949`, `1956`: the g-power table taken: `memcpy(R + 1744, Mem + 48, 648)`, then
  `memcpy(Mem + 48, R + 1024, 648)`, returning to `1956`, `1960`;
- `1960`: the closure's captures at body `1024` to `1088`; the outputs' `Vec<Option<Out>>` of `segs`
  slots of `584` bytes: past `isize::MAX` the stop `4927`; with slots `__rust_alloc(584 segs, 8)`
  returning to `1988` (a null result is the stop `4929`), else the dangling `8`; then the closure's
  environment (`704`, `1704`, `1712`, `448`) and `Launch` (`2006`).

The templates are `Serial.Base`'s `sc` with `memcpy`'s GOT slot (region `13`, ghost `45`, a label,
read-only), the dispatch's count `segs` (frame word `80`, ghost `46`), the bounds' pointer (`120`,
ghost `47`) and length (`88`, ghost `48`), the `Mem`'s pages' pointer and count (`Mem + 8`,
`Mem + 16`, ghosts `56`, `55`). Frame offset `o` is body offset `o - 8`. The cuts' own ghosts are
from `49` on.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- The frame's word at body offset `o` (region offset `o + 8`). -/
def fl (o n : Nat) : Sym := .load 0 (o + 8) n

/-- The words every cut of part (b) has: `memcpy`'s GOT slot, `segs`, the bounds' pointer and
length, the `Mem`'s pages' pointer and count. -/
def pw : List Write :=
  [⟨13, 0, 8, .label "memcpy"⟩, ⟨0, 80, 8, .var 46⟩, ⟨0, 120, 8, .var 47⟩, ⟨0, 88, 8, .var 48⟩,
    ⟨3, 8, 8, .var 56⟩, ⟨3, 16, 8, .var 55⟩]

/-- A cut of part (b) at `i`: `memcpy`'s GOT slot (region `13`), then the windows `rs` from region
`14` (aliases `al`, read-only `ro`). -/
def pc (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro : List Nat := [])
    (ret : Nat := 0) : Cut2 :=
  sc i regs (words := pw ++ words) (rs := (45, 8) :: rs) (al := al) (ro := 13 :: ro)
    (labs := [(gotLabel "memcpy", 13)]) (ret := ret)

/-- `&bounds[segs]`. -/
def lastAt : Sym := .bin .add .W64 (.var 47) (.bin .mul .W64 (.var 46) (.lit 8))

/-- `1873` (`Ready`): RBX the bounds' pointer; `bounds[0]` (region `14`) and `bounds[segs]` (region
`15`, ghost `49`), read-only. -/
def cReady : Cut2 :=
  pc 1873 [(.rbx, .var 47)] (rs := [(47, 8), (49, 8)]) (al := [(.var 47, 14, 0), (lastAt, 15, 0)])
    (ro := [14, 15]) (ret := 1880)

/-- `Prediction::own`'s result at body `1024`, two words (ghosts `50`, `51`), as part (a)'s `oW`. -/
def ownW : List Write := [⟨0, 1032, 8, .var 50⟩, ⟨0, 1040, 8, .var 51⟩]

/-- `1880`, after `Prediction::own`. -/
def cOwn : Cut2 := pc 1880 [] (words := ownW) (ret := 1932)

/-- `par_lo` at body `768` (tag and value, ghosts `59`, `60`). -/
def parW : List Write := [⟨0, 776, 4, .var 59⟩, ⟨0, 780, 4, .var 60⟩]

/-- `1932`, after `__rust_alloc(8 pages, 8)`: RAX the pages' copy (ghost `54`) or null, R15 the
pages' count, R12 their pointer, RBX `8 pages`. -/
def cPages : Cut2 :=
  pc 1932 [(.rax, .var 54), (.r15, .var 55), (.r12, .var 56), (.rbx, .bin .mul .W64 (.var 55) (.lit 8))]
    (words := ownW ++ parW) (ret := 1939)

/-- `1939`, after `memcpy`: R14 the pages' copy, R15 the count. -/
def cCopied : Cut2 := pc 1939 [(.r14, .var 54), (.r15, .var 55)] (words := ownW ++ parW)

/-- `1942` (`.LBB485_269`): R14 the pages' copy or the dangling `8` (ghost `57`), R15 the count. -/
def cVec : Cut2 := pc 1942 [(.r14, .var 57), (.r15, .var 55)] (words := ownW ++ parW) (ret := 1949)

/-- The pages' `Vec` at body `776` (capacity, pointer, length). -/
def pagesW : List Write := [⟨0, 784, 8, .var 55⟩, ⟨0, 792, 8, .var 57⟩, ⟨0, 800, 8, .var 55⟩]

/-- `1949`, after `GPow::new(0)` into body `1024`. -/
def cNew : Cut2 := pc 1949 [] (words := parW ++ pagesW) (ret := 1956)

/-- The registers past the first `memcpy`: R14 `R + 1744`, RBX `Mem + 48`, R15 `memcpy`. -/
def takeRegs : List (Reg64 × Sym) := [(.r14, .ptr 0 1752), (.rbx, .ptr 3 48), (.r15, .label "memcpy")]

/-- `1956`, after `memcpy(R + 1744, Mem + 48, 648)`. -/
def cTake : Cut2 := pc 1956 takeRegs (words := parW ++ pagesW) (ret := 1960)

/-- `1960`, after `memcpy(Mem + 48, R + 1024, 648)`. -/
def cPut : Cut2 := pc 1960 [(.r14, .ptr 0 1752)] (words := parW ++ pagesW) (ret := 1988)

/-- The closure's captures at body `1024`: the bounds' pointer and length, the prediction, the
pages' `Vec`, `par_lo`, the table, the `Run`, its counts, the plan. -/
def capW : List Write :=
  [⟨0, 1032, 8, .var 47⟩, ⟨0, 1040, 8, .var 48⟩, ⟨0, 1048, 8, .ptr 0 336⟩, ⟨0, 1056, 8, .ptr 0 784⟩,
    ⟨0, 1064, 8, .ptr 0 776⟩, ⟨0, 1072, 8, .ptr 0 1752⟩, ⟨0, 1080, 8, .ptr 4 0⟩,
    ⟨0, 1088, 8, .ptr 4 24⟩, ⟨0, 1096, 8, .ptr 2 0⟩]

/-- `1988`, after `__rust_alloc(584 segs, 8)`: RAX the outputs (ghost `58`) or null, RBX `584 segs`,
R14 the alignment `8`. -/
def cOuts : Cut2 :=
  pc 1988 [(.rax, .var 58), (.rbx, .bin .mul .W64 (.var 46) (.lit 584)), (.r14, .lit 8)]
    (words := parW ++ pagesW ++ capW)

/-- The outputs' `Vec` at body `528` (capacity, ghost `61`; pointer, ghost `58`; length `0`) and the
closure's environment: `R + 704` holds the outputs' pointer, `R + 1704` holds `R + 704` and
`R + 1024`, `R + 448` holds `R + 1704`. -/
def envW : List Write :=
  [⟨0, 536, 8, .var 61⟩, ⟨0, 544, 8, .var 58⟩, ⟨0, 552, 8, .lit 0⟩, ⟨0, 712, 8, .var 58⟩,
    ⟨0, 1712, 8, .ptr 0 712⟩, ⟨0, 1720, 8, .ptr 0 1032⟩, ⟨0, 456, 8, .ptr 0 1712⟩]

/-- `2006` (`Launch`): RBX the outputs' bytes, which the dispatch keeps for the merge. -/
def cLaunch : Cut2 :=
  pc 2006 [(.rbx, .bin .mul .W64 (.var 46) (.lit 584))] (words := parW ++ pagesW ++ capW ++ envW)

/-- The cuts of part (b)'s walks: its own, the stops `4927`, `4929` (the outputs' `handle_error`)
and `5076` (the pages' copy's). -/
def prepCuts : List Nat :=
  [1873, 1880, 1932, 1939, 1942, 1949, 1956, 1960, 1988, 2006, 4927, 4929, 5076]

open NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsRun in
/-- 2006 is a cut of this list, so each walk with it ends there. -/
instance fence2006Prep : FenceAt 2006 code jumpTargets prepCuts := ⟨[2006], by heavy_decide, code_noInd⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
