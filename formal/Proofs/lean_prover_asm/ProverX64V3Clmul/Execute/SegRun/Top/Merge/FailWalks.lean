module

public import ProverX64V3Clmul.Execute.Ends.Drop
public meta import ProverX64V3Clmul.Execute.Ends.Drop
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s failures in `segments::run` (x86-64): the frees' walks

A failed check of output `j` frees, from the frame, the blocks the merge holds, then goes on to
`MergeFail` (`4345`, `.LBB485_694`):

- `4332` (`.LBB485_689`): `start_of(r)`'s block (R12), if its length (R14) is not `0`; then `4339`;
- `4339` (`.LBB485_692`): `end`'s block (the frame's word `128`), if `nn` (the word `224`) is not
  `0`; then `4345`;
- `4364` (`.LBB485_519`), after a conflict or a spread failed: the error's site block (the word
  `496`), if RAX (its capacity) is not `0`; then `4370` (`.LBB485_521`): the error's string (`504`,
  capacity `512`) if its fault is the fifth (`284`); then `4339`;
- `4794`, after the error's drop glue: on to `4339`.

Each walk runs in the exits' environment (`Ends.exitS`: the frame, `2456` bytes from `R - 8`, and
`free`'s GOT slot); its leaves are checked against shapes (`Ends.meets`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.Ends (LSpec meets cZ cT)
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The frees' state: the frame (`2456` bytes from `R - 8`) and `free`'s GOT slot. -/
abbrev failS : SState := Ends.exitS 2456

/-- The return address's write of a call. -/
def retW : List Write := [⟨0, 0, 8, .retAddr⟩]

/-- A test's shapes: `c` true, on to `i`; else `free(x)`, back at `i`. -/
def freeSp (c : SBool) (x : Sym) (i : Nat) : List LSpec :=
  [⟨[(c, true)], .at i, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(c, false)], .callAt (.load 1 0 8) i, retW, [(.rsp, .ptr 0 0), (.rdi, x)]⟩]

/-- `4339`'s shapes: `nn = 0`, else `free(A)`. -/
def failASp : List LSpec := freeSp (cZ (.load 0 232 8)) (.load 0 136 8) 4345

/-- `4332`'s shapes: `len = 0`, else `free(B)`. -/
def failBSp : List LSpec := freeSp (cT (.reg .r14)) (.reg .r12) 4339

/-- `4364`'s shapes: the site's capacity `0`, else `free(site)`. -/
def errFreeSp : List LSpec := freeSp (cT (.reg .rax)) (.load 0 504 8) 4370

/-- The error's fault not the fifth (`cmpl $5, 284(%rsp)`, `jne`). -/
def cNot5 : SBool := (SBool.cmp .eq .W32 (.load 0 292 4) (.lit 5)).not

/-- `4370`'s shapes: not the fifth fault, or no string, on to `4339`; else `free(string)`. -/
def errStrSp : List LSpec :=
  [⟨[(cNot5, true)], .at 4339, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 520 8), true), (cNot5, false)], .at 4339, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cZ (.load 0 520 8), false), (cNot5, false)], .callAt (.load 1 0 8) 4339, retW,
      [(.rsp, .ptr 0 0), (.rdi, .load 0 512 8)]⟩]

/-- `4794`'s shape: on to `4339`. -/
def errDroppedSp : List LSpec := [⟨[], .at 4339, [], [(.rsp, .ptr 0 8)]⟩]

end

set_option Elab.async false

sym_walk wFailA := run code jumpTargets [4345] 4339 failS
sym_walk wFailB := run code jumpTargets [4339] 4332 failS
sym_walk wErrFree := run code jumpTargets [4370] 4364 failS
sym_walk wErrStr := run code jumpTargets [4339] 4370 failS
sym_walk wErrDropped := run code jumpTargets [4339] 4794 failS

/-- **The frees' walks**, their leaves of the shapes. -/
public theorem failA_meets : ∃ lv, run code jumpTargets [4345] 4339 failS = some lv ∧
    meets lv failASp = true := ⟨_, wFailA, by decide⟩

public theorem failB_meets : ∃ lv, run code jumpTargets [4339] 4332 failS = some lv ∧
    meets lv failBSp = true := ⟨_, wFailB, by decide⟩

public theorem errFree_meets : ∃ lv, run code jumpTargets [4370] 4364 failS = some lv ∧
    meets lv errFreeSp = true := ⟨_, wErrFree, by decide⟩

public theorem errStr_meets : ∃ lv, run code jumpTargets [4339] 4370 failS = some lv ∧
    meets lv errStrSp = true := ⟨_, wErrStr, by decide⟩

public theorem errDropped_meets : ∃ lv, run code jumpTargets [4339] 4794 failS = some lv ∧
    meets lv errDroppedSp = true := ⟨_, wErrDropped, by decide⟩

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
