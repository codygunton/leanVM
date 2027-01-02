module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Verifier.MapBTreeMap
public import Bridge.ProverX64V3Clmul.Code.Verifier.PairDriftsortMain
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure0
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure02
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure04
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteStr
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteAll
public import Bridge.ProverX64V3Clmul.Code.Runtime.LockContended
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtRefString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtLowerHex
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInitDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInnerDropSlow
public import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice
public import Bridge.ProverX64V3Clmul.Code.Runtime.VecVecU8GrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpanDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadCellInitClosure
public import Bridge.ProverX64V3Clmul.Code.Runtime.AbortInternal
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakOutputWordWindows
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakInputWordWindows
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart

/-!
# More functions of the x86-64 prover pin

Written by `rustc_prover/ingest/inventory.py`. `proverFunctionsMore`: 24 ingested functions of the pinned prover that
`proverFunctions` (`Functions.lean`) does not have, each as its entry label and its ingested code. All but two are the
standard library's code. `layout_of` reaches the drop of a `BTreeMap<usize, u64>`, and the stable sort of the map's pairs
with what it calls, compiled for the crate `verifier` (`VERIFIER_LIBRARY` in `rustc_prover/ingest/gaps.py`).
`execute_once` calls `std::env::var::inner`. `__eprint` reaches the writer for stderr, `write_str` with `write_all`, and
the wait for a lock that another thread has. `execute_once` and `walk` print `&String` and `u64` in hexadecimal. The
start of the pool drops what a refused thread leaves. A thread starts in `thread_start`, which creates the key of its
destructors with `lazy_init`.
The worker's spawn hooks drop an empty slice of boxed closures. The openings' bytes grow a `Vec<Vec<u8>>`. The prover's steps
drop tracing spans. A new thread initializes its `OnceLock<Thread>` with a closure (`RUNTIME` in
`rustc_prover/ingest/wrappers.py`). `prove_execution` gives `weights_of` the addresses of two functions of the crate
`verifier`, `output_word_windows` and `input_word_windows`, which it calls through a register.

`proverFunctionsAside`, the last of them (1), is not among the functions that the hosts of the examples are built
from (`proverFunctionsMain` is): they have a stand-in at its label, until the start of a thread (`thread_start`) is proved
(`aside` in `rustc_prover/ingest/inventory.json`).
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64

/-- The functions of `proverFunctionsMore` that the hosts of the examples have. -/
def proverFunctionsMain : List (String × Program) := [
    (ProverX64V3Clmul.Verifier.MapBTreeMap.entryLabel, ProverX64V3Clmul.Verifier.MapBTreeMap.code),
    (ProverX64V3Clmul.Verifier.PairDriftsortMain.entryLabel, ProverX64V3Clmul.Verifier.PairDriftsortMain.code),
    (ProverX64V3Clmul.Verifier.SortByClosure0.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure0.code),
    (ProverX64V3Clmul.Verifier.SortByClosure02.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure02.code),
    (ProverX64V3Clmul.Verifier.SortByClosure03.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure03.code),
    (ProverX64V3Clmul.Verifier.SortByClosure04.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure04.code),
    (ProverX64V3Clmul.Runtime.EnvVarInner.entryLabel, ProverX64V3Clmul.Runtime.EnvVarInner.code),
    (ProverX64V3Clmul.Runtime.StderrWriteStr.entryLabel, ProverX64V3Clmul.Runtime.StderrWriteStr.code),
    (ProverX64V3Clmul.Runtime.StderrWriteAll.entryLabel, ProverX64V3Clmul.Runtime.StderrWriteAll.code),
    (ProverX64V3Clmul.Runtime.LockContended.entryLabel, ProverX64V3Clmul.Runtime.LockContended.code),
    (ProverX64V3Clmul.Runtime.FmtRefString.entryLabel, ProverX64V3Clmul.Runtime.FmtRefString.code),
    (ProverX64V3Clmul.Runtime.FmtLowerHex.entryLabel, ProverX64V3Clmul.Runtime.FmtLowerHex.code),
    (ProverX64V3Clmul.Runtime.ThreadInitDrop.entryLabel, ProverX64V3Clmul.Runtime.ThreadInitDrop.code),
    (ProverX64V3Clmul.Runtime.ThreadInnerDropSlow.entryLabel, ProverX64V3Clmul.Runtime.ThreadInnerDropSlow.code),
    (ProverX64V3Clmul.Runtime.LazyKeyLazyInit.entryLabel, ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code),
    (ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.entryLabel, ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code),
    (ProverX64V3Clmul.Runtime.VecVecU8GrowOne.entryLabel, ProverX64V3Clmul.Runtime.VecVecU8GrowOne.code),
    (ProverX64V3Clmul.Runtime.SpanDrop.entryLabel, ProverX64V3Clmul.Runtime.SpanDrop.code),
    (ProverX64V3Clmul.Runtime.EnteredSpanDrop.entryLabel, ProverX64V3Clmul.Runtime.EnteredSpanDrop.code),
    (ProverX64V3Clmul.Runtime.ThreadCellInitClosure.entryLabel, ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code),
    (ProverX64V3Clmul.Runtime.AbortInternal.entryLabel, ProverX64V3Clmul.Runtime.AbortInternal.code),
    (ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.entryLabel,
      ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code),
    (ProverX64V3Clmul.Verifier.KeccakInputWordWindows.entryLabel,
      ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code) ]

/-- The functions of `proverFunctionsMore` that the hosts of the examples do not have. -/
def proverFunctionsAside : List (String × Program) := [
    (ProverX64V3Clmul.Runtime.ThreadStart.entryLabel, ProverX64V3Clmul.Runtime.ThreadStart.code) ]

/-- The ingested functions of the pinned prover that `proverFunctions` does not have. -/
def proverFunctionsMore : List (String × Program) := proverFunctionsMain ++ proverFunctionsAside

end ProverAsm.Statement.X64
