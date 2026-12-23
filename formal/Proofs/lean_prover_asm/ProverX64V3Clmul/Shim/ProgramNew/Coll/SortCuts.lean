module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts

/-!
# `Program::new`'s sort (`.LBB188_309` to `.LBB188_310`): the cuts

From `srt` the code copies the `Vec`'s words to `256(%rsp)`; below two entries it is sorted; from
21 it calls `driftsort_main`; from 2 to 20 an inline insertion sort by the entries' lengths:

- `ss` (`.LBB188_316`, the outer loop): entries `i` and `i + 1` (region `11`, base ghost `91`), RCX
  and R8 their addresses, RAX `32 (i + 1)` (ghost `93`), RSI the buffer's end (`92`);
- `si` (`.LBB188_318`, the inner loop): the hole at `h` (R9 `32 h`, ghost `95`), entries `h - 1`
  and `h` (region `11`, base ghost `94`); the entry taken out at `336(%rsp)` (ghosts `98`, `99`,
  `100`) and RDX (`96`, its length); RCX entry `i + 1`'s address (`97`);
- `si2` (after the hole's test, `h ≥ 2`): entries `h - 2` to `h` (region `11`, base ghost `103`);
- `sw` (`.LBB188_314`): the entry put back at the hole (region `11`, base ghost `101`), R8 the
  hole's end (`102`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The words of the sort: `psh`'s. -/
def sW : List Write := cwx ++ [slotW 256 (.var 77), slotW 264 (.var 73), slotW 272 (.var 77)]

/-- With the entry taken out at `336(%rsp)`. -/
def sWi : List Write := sW ++ [slotW 336 (.var 98), slotW 344 (.var 99), slotW 352 (.var 100)]

/-- The alignment of the frame's `256(%rsp)` and `336(%rsp)`. -/
def sAl : List (Sym × Nat) := [alignFactAt 0 (slot 256) 16, alignFactAt 0 (slot 336) 16]

/-- The registers every sort cut keeps: the buffer, its end, `32 (i + 1)`, the words left. -/
def sR : List (Reg64 × Sym) :=
  [(.rdi, .var 73), (.rsi, .var 92), (.rax, .var 93), (.rbx, .var 67), (.r13, .var 67)]

/-- **The outer loop** at entry `i`. -/
def ss : Cut2 :=
  mk label_316Offset ([(.rcx, .ptr 11 0), (.r8, .bin .add .W64 (.ptr 11 0) (.lit 32))] ++ sR) sW
    (extra := [(91, 64)]) (born := [11]) (bounds := sAl)

/-- **The inner loop** with the hole at `h`. -/
def si : Cut2 :=
  mk label_318Offset ([(.r9, .var 95), (.rdx, .var 96), (.rcx, .var 97)] ++ sR) sWi
    (extra := [(94, 64)]) (born := [11]) (aliases := [(.bin .add .W64 (.var 73) (.var 95), 11, 32)])
    (bounds := sAl)

/-- **The inner loop's compare**, the hole at `h ≥ 2`. -/
def si2 : Cut2 :=
  mk (label_318Offset + 6) ([(.r8, .var 95), (.rdx, .var 96), (.rcx, .var 97)] ++ sR) sWi
    (extra := [(103, 96)]) (born := [11]) (aliases := [(.bin .add .W64 (.var 73) (.var 95), 11, 64)])
    (bounds := sAl)

/-- **The entry put back** at the hole. -/
def sw : Cut2 :=
  mk label_314Offset ([(.r9, .ptr 11 0), (.r8, .var 102), (.rdx, .var 96), (.rcx, .var 97)] ++ sR)
    sWi (extra := [(101, 32)]) (born := [11]) (aliases := [(.var 102, 11, 32)]) (bounds := sAl)

/-- **After `driftsort_main`**: RBX the words left. -/
def da : Cut2 := mk (label_321Offset + 3) [(.rbx, .var 67)] sW (bounds := sAl)

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
