module

public import ProverX64V3Clmul.Hints.Contract

/-!
# The read-only strings `ExecError::new` reads (x86-64)

`ExecError::new` (`_RNvMs2_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_9ExecError3new`,
`.Lfunc_begin476`) builds the error's site string from two `.rodata` strings. They are the
`<unknown fn>` name for a pc without a site, and the `format_args!` template ` (line …)`. Both walks
call it on an error, so both preconditions (`SegWalkPre`, `WorkerPre`, `WalkMemPre`) state the same
fact, `ErrConstsAt`: the strings' bytes, and read-only data off the stack and not the runtime's
(`ConstArea`). Neither string is 16-aligned (`.rodata.str1.1` is a 1-aligned merge-strings
section), so this is not a `HashTable.PoolsAt`.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints

@[expose] public section

/-- `<unknown fn>`, the site's name for a pc without one: `.ascii "<unknown fn>"`, 12 bytes, in
its own `.rodata..Lanon.956c2138a7bb8df15f36d286a72196fe.35` section (pinned
`prover-x86v3clmul.s`, line 447366); `ExecError::new` takes its address with `leaq` (lines 183619
and 183660). -/
def unknownFnLabel : Label := ".Lanon.956c2138a7bb8df15f36d286a72196fe.35"

/-- The site's `format_args!` template, `.asciz "\300\007 (line \300\001)"`, 13 bytes, in
`.rodata.str1.1` (pinned `prover-x86v3clmul.s`, line 447372); `ExecError::new` takes its address
with `leaq` (line 183652). -/
def lineTemplateLabel : Label := ".Lanon.956c2138a7bb8df15f36d286a72196fe.36"

/-- **The strings `ExecError::new` reads**, each label with its bytes: `<unknown fn>` (ASCII),
and the template: `0xc0 0x07`, ` (line `, `0xc0 0x01`, `)`, the terminating zero. -/
def errConsts : List (Label × List UInt8) :=
  [(unknownFnLabel, [60, 117, 110, 107, 110, 111, 119, 110, 32, 102, 110, 62]),
    (lineTemplateLabel, [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0])]

/-- The strings' regions. -/
def errConstRegions [Kraken.Labels] : List Region :=
  errConsts.map fun p ↦ (addrOf p.1, p.2.length)

/-- **The strings in memory `d`.** -/
def ErrBytesAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ p ∈ errConsts, BytesAt d (addrOf p.1) p.2

/-- **The strings at `m`, for a call with `S` bytes of stack**: their bytes (`ErrBytesAt`), and
read-only data that does not wrap around, apart from the stack and its return address, none the
runtime's (`ConstArea`). -/
def ErrConstsAt [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) : Prop :=
  ErrBytesAt m.dmem ∧ ∀ r ∈ errConstRegions, ConstArea σ m S r.1 r.2

end

end ProverX64V3Clmul.Execute
