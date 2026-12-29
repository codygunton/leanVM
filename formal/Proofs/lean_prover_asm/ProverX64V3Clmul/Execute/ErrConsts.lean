module

public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Execute.FormatContract

/-!
# The read-only strings the walks' error paths read (x86-64)

`ExecError::new` (`_RNvMs2_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_9ExecError3new`,
`.Lfunc_begin476`) builds the error's site string from two `.rodata` strings. They are the
`<unknown fn>` name for a pc without a site, and the `format_args!` template ` (line …)`.
`Stream::pop` (`.Lfunc_begin539`) builds a `Fault::Witness` message on each of its three failing
paths from a `format_args!` template of its own (`popTemplates`). Both walks call them on an error,
so both preconditions (`SegWalkPre`, `WorkerPre`, `WalkMemPre`) state the same fact, `ErrConstsAt`:
the strings' bytes, and read-only data off the stack and not the runtime's (`ConstArea`). `format_inner`, which
formats all four templates, reads two more constants of the program (`FmtConstsAt`): `errConsts` holds them too. No string
is 16-aligned (`.rodata.str1.1` is a 1-aligned merge-strings section), so this is not a
`HashTable.PoolsAt`.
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

/-- `Stream::pop`'s template for a stream without entries, `"no witness stream `{name}`"`:
`.asciz "\023no witness stream `\300\001`"`, 24 bytes, in `.rodata.str1.1` (pinned
`prover-x86v3clmul.s`, line 450518); `.LBB539_7` takes its address with `leaq` (line 225338). -/
def popMissingLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.204"

/-- `Stream::pop`'s template for an exhausted stream, `"witness stream `{name}` exhausted (needs
entry {}, has {})"`: `.asciz`, 56 bytes, in `.rodata.str1.1` (pinned `prover-x86v3clmul.s`,
line 450523); `.LBB539_2` takes its address with `leaq` (line 225376). -/
def popExhaustedLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.205"

/-- `Stream::pop`'s template for an entry of the wrong length, `"witness `{name}` entry {} holds {}
values, the destination {len}"`: `.asciz`, 58 bytes, in `.rodata.str1.1` (pinned
`prover-x86v3clmul.s`, line 451357); `.LBB539_5` takes its address with `leaq` (line 225413). -/
def popLengthLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.326"

/-- **The strings the error paths read**, each label with its bytes: `ExecError::new`'s
`<unknown fn>` (ASCII) and template (`0xc0 0x07`, ` (line `, `0xc0 0x01`, `)`, the terminating
zero); then `Stream::pop`'s three templates (`popTemplates`) as the pinned standard library encodes
them (each piece's length and each argument's spec `0xc0 n` inline, the terminating zero), in the
order of its failing paths: no entries, exhausted, wrong length; then the two constants `format_inner`
reads: the decimal digits and the start of `String`'s `fmt::Write` table, whose words are labels' addresses. -/
def errConsts [Kraken.Labels] : List (Label × List UInt8) :=
  [(unknownFnLabel, [60, 117, 110, 107, 110, 111, 119, 110, 32, 102, 110, 62]),
    (lineTemplateLabel, [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0]),
    (popMissingLabel, [19, 110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101,
      97, 109, 32, 96, 192, 1, 96, 0]),
    (popExhaustedLabel, [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32,
      96, 192, 25, 96, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 40, 110, 101, 101, 100,
      115, 32, 101, 110, 116, 114, 121, 32, 192, 6, 44, 32, 104, 97, 115, 32, 192, 1, 41, 0]),
    (popLengthLabel, [9, 119, 105, 116, 110, 101, 115, 115, 32, 96, 192, 8, 96, 32, 101, 110, 116,
      114, 121, 32, 192, 7, 32, 104, 111, 108, 100, 115, 32, 192, 25, 32, 118, 97, 108, 117, 101,
      115, 44, 32, 116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 192,
      0]),
    (fmtDigitsLabel, fmtDigits), (strWriteVtLabel, strWriteVtBytes)]

/-- No constant is empty. -/
theorem errConsts_pos [Kraken.Labels] : ∀ p ∈ errConsts, 0 < p.2.length := by
  intro p hp
  simp only [errConsts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.lt_of_lt_of_eq (by decide) fmtDigits_length.symm
  · exact Nat.lt_of_lt_of_eq (by decide) strWriteVtBytes_length.symm

/-- **`Stream::pop`'s three templates**, and `format_inner`'s constants: `errConsts` past `ExecError::new`'s two
strings. -/
def popTemplates [Kraken.Labels] : List (Label × List UInt8) := errConsts.drop 2

/-- The strings' regions. -/
def errConstRegions [Kraken.Labels] : List Region :=
  errConsts.map fun p ↦ (addrOf p.1, p.2.length)

/-- No region is empty. -/
theorem errConstRegion_pos [Kraken.Labels] : ∀ r ∈ errConstRegions, 0 < r.2 := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  exact errConsts_pos p hp

theorem fmtDigits_mem [Kraken.Labels] : (fmtDigitsLabel, fmtDigits) ∈ errConsts := by
  simp [errConsts]

theorem strWriteVt_mem [Kraken.Labels] : (strWriteVtLabel, strWriteVtBytes) ∈ errConsts := by
  simp [errConsts]

/-- **The strings in memory `d`.** -/
def ErrBytesAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ p ∈ errConsts, BytesAt d (addrOf p.1) p.2

/-- **`format_inner`'s constants** are among them. -/
theorem ErrBytesAt.fmtConsts [Kraken.Labels] {d : DataMem} (h : ErrBytesAt d) : FmtConstsAt d :=
  .of_bytes (h _ fmtDigits_mem) (h _ strWriteVt_mem)

/-- **The strings at `m`, for a call with `S` bytes of stack**: their bytes (`ErrBytesAt`), and
read-only data that does not wrap around, apart from the stack and its return address, none the
runtime's (`ConstArea`). -/
def ErrConstsAt [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) : Prop :=
  ErrBytesAt m.dmem ∧ ∀ r ∈ errConstRegions, ConstArea σ m S r.1 r.2

/-- **`Stream::pop`'s templates at `m`, for a call with `S` bytes of stack**: each one's bytes,
read-only data off the stack and not the runtime's (`ConstArea`). -/
def PopTemplatesAt [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) : Prop :=
  ∀ p ∈ popTemplates, BytesAt m.dmem (addrOf p.1) p.2 ∧ ConstArea σ m S (addrOf p.1) p.2.length

/-- The error paths' strings hold `Stream::pop`'s templates. -/
theorem ErrConstsAt.popTemplatesAt [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat}
    (h : ErrConstsAt σ m S) : PopTemplatesAt σ m S := fun p hp ↦
  have hm : p ∈ errConsts := List.mem_of_mem_drop hp
  ⟨h.1 p hm, h.2 _ (List.mem_map_of_mem hm)⟩

end

end ProverX64V3Clmul.Execute
