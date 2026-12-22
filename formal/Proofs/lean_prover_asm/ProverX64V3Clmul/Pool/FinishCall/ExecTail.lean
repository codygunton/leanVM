module

public import ProverX64V3Clmul.Pool.FinishCall.ExecCopy
public meta import ProverX64V3Clmul.Pool.FinishCall.ExecCopy
import ProverAsm.Heavy

/-!
# `finish`'s tail in `segments::run`, run by the symbolic executor (x86-64)

After the count pass (`L731`, directive `4567`), `finish` clears `IN_TASK`, appends each output's
Keccak steps to `steps` (`L735` to `L734`: `memcpy`, after `do_reserve_and_handle` when short),
allocates the parts (`L739`), fills them (`L744`, `L746`), calls `RowSet::append` (`L747`), and frees
the parts and the count pass's buffer (`L750`), to `L752` (`4680`).

Frame offsets: region 0 is `run`'s frame from `R - 8`, so the frame's word at `R + o` is
`load 0 (o + 8)`: `[R + 16]` the outputs' count `L`, `[R + 24]` their base, `[R + 104]` their end,
`[R + 272]` `steps`' address, `[R + 528]`/`[R + 536]` the count pass's buffer's capacity and address,
`[R + 992]` the run's `RowSet`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The tail's jumps, from `jumpTable code`. -/
def tjt : List (Nat × Nat) :=
  [(4570, 4628), (4575, 4591), (4590, 4613), (4597, 4601), (4599, 4576), (4600, 4584), (4612, 4576),
    (4622, 5174), (4625, 4631), (4627, 4654), (4630, 4663), (4651, 4639), (4653, 4663), (4671, 4674),
    (4676, 4679)]

/-- The tail's cuts. -/
def tailCuts : List Nat := [4591, 4584, 4609, 4613, 4621, 4639, 4654, 4663, 4669, 4674, 4679, 5174]

/-- `RowSet::append`'s label. -/
def rowSetAppendL : Label :=
  "_RNvMs0_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceNtB5_6RowSet6append"

/-- At `L731`: the frame, `IN_TASK` (RAX), `steps`' header (the frame's word at `272`). -/
def tail0S : SState := initRo [] [2456, 1, 24] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] [] []
  [(.load 0 280 8, 2, 0)]

/-- At `L735`: the frame, `steps`' header, output `R15` (read-only). -/
def tailLS : SState := (initRo [2, 3] [2456, 24, 584, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 2 0)] [] []
  [(.load 0 280 8, 1, 0), (.label "memcpy@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8 (.label "memcpy")

/-- After `do_reserve_and_handle` and `memcpy`: the frame, `steps`' header. -/
def tailHS : SState := (initRo [2] [2456, 24, 8] [(.rsp, .ptr 0 8)] [] []
  [(.load 0 280 8, 1, 0), (.label "memcpy@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "memcpy")

/-- After `RowSet::append`: the frame, `free`'s GOT slot. -/
def tailFS : SState := (initRo [1] [2456, 8] [(.rsp, .ptr 0 8)] [] []
  [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "free")

/-- At `L744`: two parts' entries at `RDX - 40`, two outputs' words from `RSI - 600`. -/
def tailPS : SState := initRo [2] [2456, 48, 600] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 40), (.rsi, .ptr 2 600)]

/-- At `L746`: part `RAX`'s entry, output `RAX`'s words at `32`. -/
def tailTS : SState := initRo [2] [2456, 24, 16] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rbx)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)), 1, 0),
    (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rax) (.lit 584)), 2, -32)]

end

set_option Elab.async false

sym_walk t0 := run code tjt tailCuts 4567 tail0S
sym_walk tL := run code tjt tailCuts 4591 tailLS
sym_walk tR := run code tjt tailCuts 4609 tailHS
sym_walk tM := run code tjt tailCuts 4584 tailHS
sym_walk tB := run code tjt tailCuts 4613 scanFr
sym_walk tA := run code tjt tailCuts 4621 scanFr
sym_walk tP := run code tjt tailCuts 4639 tailPS
sym_walk tT := run code tjt tailCuts 4654 tailTS
sym_walk tC := run code tjt tailCuts 4663 scanFr
sym_walk tF1 := run code tjt tailCuts 4669 tailFS
sym_walk tF2 := run code tjt tailCuts 4674 tailFS

end ProverX64V3Clmul.Pool.FinishCall
