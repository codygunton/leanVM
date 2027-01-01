module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverAsm.Field.F192Lanes
public import ProverX64V3Clmul.Whir.Rounds.Msg.Site
import ProverAsm.Heavy

/-!
# `round_msg_lsb`: the cuts of its own code (x86-64)

Before the dispatch: the entry (`c0`); the loop on the caller's thread (`c47` its head, `c76` the return of `adjacent_dots`); `posix_memalign`'s return (`c165`), the slots allocated (`c195`), the
two loops that empty them (`c213`, four a turn; `c230`, one), the slots empty (`c235`), `__tls_get_addr`'s return (`c245`), and the tasks: by the function (`c257`) or on the pool (`c264`).
After it: the site's end (`c373`), the loop over the slots (`c401`), its end (`c457`), `free`'s return (`c472`). `c483`, the reduction of the sums, is the end of both ways.

Regions: `0` the frame; then the read-only ones (`TOPOLOGY`, `posix_memalign`'s GOT slot, the reduction's table; after the dispatch the table and `free`'s GOT slot); then the written ones:
`IN_TASK`, the result, and a part of the slots' block. The ghosts from `18` on: `18`, `19`, `20`, `22`, `23` addresses of regions; `30` to `41` the twelve words of the sums.
-/

namespace ProverX64V3Clmul.Whir.Rounds.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- The frame: six pushes, `328` bytes, and the slot of a callee's return address. -/
abbrev F : Nat := 384

/-- The reduction's table. -/
def tabW (r : Nat) : List Write := [⟨r, 0, 8, .lit tab0⟩, ⟨r, 8, 8, .lit tab1⟩]

/-- The caller's registers and the return address. -/
def saved : List Write :=
  [⟨0, 384, 8, .var 16⟩, ⟨0, 376, 8, .var 7⟩, ⟨0, 368, 8, .var 15⟩, ⟨0, 360, 8, .var 14⟩, ⟨0, 352, 8, .var 13⟩, ⟨0, 344, 8, .var 12⟩, ⟨0, 336, 8, .var 1⟩]

def ro0 : List (Nat × Nat) := [(18, 20), (19, 8), (22, 16)]
def labs0 : List (Label × Nat) := [(topologyLabel, 1), ("posix_memalign@GOTPCREL", 2), (".LCPI670_0", 3)]
def roW : List Write := [⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "posix_memalign"⟩] ++ tabW 3
def ow0 : List (Nat × Nat) := [(20, 1), (5, 48)]

/-- Before the dispatch. -/
def L0 : Lay := { F, ro := ro0, labs := labs0, words := ⟨0, 384, 8, .var 16⟩ :: roW }
/-- The result's address is at `96(%rsp)`. -/
def L1 : Lay := { F, ro := ro0, labs := labs0, words := saved ++ ⟨0, 104, 8, .var 5⟩ :: roW }

def ro2 : List (Nat × Nat) := [(22, 16), (23, 8)]
/-- After the dispatch. -/
def L2 : Lay := { F, ro := ro2, labs := [(".LCPI670_0", 1), ("free@GOTPCREL", 2)], words := saved ++ ⟨0, 104, 8, .var 5⟩ :: ⟨2, 0, 8, .label "free"⟩ :: tabW 1 }
/-- The end of both ways. -/
def L3 : Lay := { F, ro := [(22, 16)], labs := [(".LCPI670_0", 1)], words := saved ++ ⟨0, 104, 8, .var 5⟩ :: tabW 1 }

/-- `IN_TASK` is clear. -/
def itW (v : Nat) : Write := ⟨4, 0, 1, .lit v⟩
def resA : Sym × Nat × Int := (.var 5, 5, 0)

/-- **The entry.** -/
def c0 : Cut2 := L0.cut 0 [] [] ow0 [(.rsp, .ptr 0 384), (.rbx, .var 1), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbp, .var 7), (.r8, .var 8), (.r12, .var 12),
  (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] [itW 0] [] [] 76

/-! ## On the caller's thread -/

/-- The loop's constants: the lengths, the bounds. -/
def serW : List Write := [itW 0, ⟨0, 64, 8, .var 3⟩, ⟨0, 96, 8, .var 8⟩, ⟨0, 112, 8, .var 47⟩, ⟨0, 120, 8, .var 48⟩]

/-- **The head of the loop**: `30` to `41` the sums; `42`, `44` the bounds of the piece, `43` minus the lower one; `45`, `46` the pieces' addresses. -/
def c47 : Cut2 := L1.cut 47 [] [] ow0 [(.rsp, .ptr 0 8), (.rdx, .var 31), (.rsi, .var 32), (.r10, .var 33), (.r11, .var 35), (.rbp, .var 38), (.r15, .var 39), (.r8, .var 40), (.r9, .var 41),
  (.rbx, .var 42), (.r13, .var 43), (.rdi, .var 44), (.r14, .var 45), (.rcx, .var 46)]
  ([⟨0, 8, 8, .var 30⟩, ⟨0, 32, 8, .var 34⟩, ⟨0, 16, 8, .var 36⟩, ⟨0, 24, 8, .var 37⟩] ++ serW) [] [resA] 76

/-- The piece's sums, `adjacent_dots`' result. -/
def outW : List Write := (List.range 12).map fun i ↦ ⟨0, 240 + 8 * i, 8, .var (50 + i)⟩

/-- **The return of `adjacent_dots`.** -/
def c76 : Cut2 := L1.cut 76 [] [] ow0 [(.rsp, .ptr 0 8), (.r15, .var 31), (.rbp, .var 33), (.r12, .var 46), (.r14, .var 45), (.r13, .var 43), (.rbx, .var 49)]
  ([⟨0, 8, 8, .var 30⟩, ⟨0, 48, 8, .var 32⟩, ⟨0, 32, 8, .var 34⟩, ⟨0, 72, 8, .var 35⟩, ⟨0, 16, 8, .var 36⟩, ⟨0, 24, 8, .var 37⟩, ⟨0, 128, 8, .var 38⟩, ⟨0, 40, 8, .var 39⟩, ⟨0, 144, 8, .var 40⟩,
    ⟨0, 136, 8, .var 41⟩, ⟨0, 152, 8, .var 42⟩] ++ outW ++ serW) [] [resA] 76

/-! ## The slots, and the tasks -/

/-- The job's environment, but for the slots' view: the length, its address, `f` and `b`. -/
def envW : List Write :=
  [⟨0, 160, 8, .var 3⟩, ⟨0, 200, 8, .ptr 0 160⟩, ⟨0, 208, 8, .var 4⟩, ⟨0, 216, 8, .var 3⟩, ⟨0, 224, 8, .var 2⟩, ⟨0, 232, 8, .var 8⟩, ⟨0, 184, 8, .ptr 0 200⟩]
/-- The threads, and the two words that give them. -/
def thrW : List Write := [itW 0, ⟨0, 16, 8, .var 28⟩, ⟨0, 24, 8, .var 24⟩] ++ envW

/-- **`posix_memalign`'s return**: `23`, `24` `TOPOLOGY`'s words; `26` the tasks; `28` the threads, `27` their slots' bytes; `25` the answer, `29` the block. -/
def c165 : Cut2 := L1.cut 165 [] [] ow0 [(.rsp, .ptr 0 8), (.rax, .var 25), (.rbp, .var 23), (.r14, .var 26), (.r13, .lit 144115188075855868), (.rbx, .var 27)]
  (⟨0, 240, 8, .var 29⟩ :: thrW) [] [resA] 245

/-- **The slots are allocated.** -/
def c195 : Cut2 := L1.cut 195 [] [] ow0 [(.rsp, .ptr 0 8), (.rsi, .var 28), (.r12, .var 29), (.rbp, .var 23), (.r14, .var 26), (.r13, .lit 144115188075855868), (.r15, .var 28)]
  thrW [] [resA] 245

def rS : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rsi, .var 28), (.r12, .var 29), (.rbp, .var 23), (.rbx, .var 26), (.r15, .var 28)]

/-- **The loop that empties four slots a turn**: `31` the slots done; `35` the next four; `32` the code's pointer among them; `33` the slots of the loop, `34` the rest. -/
def c213 : Cut2 := L1.cut 213 [] [] (ow0 ++ [(35, 512)]) (rS ++ [(.rcx, .var 31), (.rdx, .var 32), (.r13, .var 33), (.rax, .var 34)]) thrW [] [resA, (.var 32, 6, 384)] 245

def slotS : Sym := .bin .add .W64 (.var 36) (.var 37)
/-- **The loop that empties one slot a turn**: `37` the offset from the first of the rest, `38` its bound; `39` the next slot. -/
def c230 : Cut2 := L1.cut 230 [] [] (ow0 ++ [(39, 8)]) (rS ++ [(.rcx, .var 36), (.rdx, .var 37), (.rax, .var 38)]) thrW [] [resA, (slotS, 6, 0)] 245

/-- **The slots are empty.** -/
def c235 : Cut2 := L1.cut 235 [] [] ow0 rS thrW [] [resA] 245

/-- The slots' view and the job's data. -/
def viewW : List Write := [⟨0, 240, 8, .var 29⟩, ⟨0, 248, 8, .lit 1⟩, ⟨0, 256, 8, .var 28⟩, ⟨0, 168, 8, .ptr 0 240⟩, ⟨0, 176, 8, .ptr 0 184⟩]
def jobW (v : Nat) : List Write := [itW v, ⟨0, 16, 8, .var 28⟩, ⟨0, 24, 8, .var 24⟩] ++ envW ++ viewW

/-- `IN_TASK`'s address, as the code computes it. -/
def itS : Sym := .bin .add .W64 (.var 40) (.label inTaskDtpoffLabel)

def rT : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .var 29), (.rbp, .var 23), (.rbx, .var 26), (.r15, .var 28)]

/-- **`__tls_get_addr`'s return.** -/
def c245 : Cut2 := L1.cut 245 [] [] ow0 (rT ++ [(.rax, .var 40)]) (jobW 0) [] [resA, (itS, 4, 0)] 263

/-- **Before the tasks.** -/
def cT (i : Nat) (ret : Nat := 0) : Cut2 := L1.cut i [] [] ow0 (rT ++ [(.r13, .var 41)]) (jobW 1) [] [resA] ret
def c257 : Cut2 := cT 257 263
def c264 : Cut2 := cT 264

/-! ## After the tasks -/

/-- **The tasks' end.** -/
def c373 : Cut2 := L2.cut 373 [] [] ow0 [(.rsp, .ptr 0 8), (.r12, .var 29), (.rbp, .var 24), (.r15, .var 28), (.r13, .var 41)] [⟨0, 16, 8, .var 28⟩, ⟨0, 24, 8, .var 25⟩] [] [resA, (.var 41, 3, 0)]

/-- The sums while the slots are added. -/
def sumR : List (Reg64 × Sym) := [(.rdi, .var 30), (.rdx, .var 31), (.rsi, .var 32), (.r10, .var 33), (.rbx, .var 34), (.r11, .var 35), (.r15, .var 39), (.r8, .var 40), (.r9, .var 41)]
def sumM : List Write := [⟨0, 16, 8, .var 36⟩, ⟨0, 24, 8, .var 37⟩]

/-- **The head of the loop over the slots**: `43` the offset of the next one, `44` the end, `45` its address. -/
def c401 : Cut2 := L2.cut 401 [] [(45, 104)] ow0 ([(.rsp, .ptr 0 8), (.r12, .var 29), (.rcx, .var 28), (.r14, .var 38), (.rax, .var 43), (.rbp, .var 44)] ++ sumR) sumM []
  [resA, (.bin .add .W64 (.var 29) (.var 43), 3, 0)]

/-- **The slots are added.** -/
def c457 : Cut2 := L2.cut 457 [] [] ow0 ([(.rsp, .ptr 0 8), (.r12, .var 29), (.rcx, .var 28), (.r14, .var 38)] ++ sumR) sumM [] [resA] 472

/-- **`free`'s return.** -/
def c472 : Cut2 := L2.cut 472 [] [] ow0 [(.rsp, .ptr 0 8), (.r14, .var 38), (.rbx, .var 40), (.r12, .var 41), (.rbp, .var 33), (.r13, .var 31)]
  ([⟨0, 8, 8, .var 30⟩, ⟨0, 48, 8, .var 32⟩, ⟨0, 32, 8, .var 34⟩, ⟨0, 72, 8, .var 35⟩, ⟨0, 40, 8, .var 39⟩] ++ sumM) [] [resA] 472

/-- The reduction of the sums, without the table's alignment. -/
def c483' : Cut2 := L3.cut 483 [] [] [(5, 48)] ([(.rsp, .ptr 0 8), (.rbp, .var 38)] ++ sumR) sumM [] [(.var 5, 2, 0)]
/-- **The reduction of the sums.** -/
def c483 : Cut2 := { c483' with bounds := [alignFact 1 16] }

/-- Where the walks stop: the cuts, and the calls of the functions that do not return. -/
def cuts : List Nat := [47, 154, 195, 213, 230, 235, 257, 264, 373, 401, 457, 483, 578, 583, 588, 591, 597, 703]

end

end ProverX64V3Clmul.Whir.Rounds.Msg
