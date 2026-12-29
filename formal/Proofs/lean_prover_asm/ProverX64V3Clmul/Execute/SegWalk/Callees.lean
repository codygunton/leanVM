module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverAsm.Model.Execute.Emit
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.SegWalk.PlaceValueTables

/-!
# `walk::<Segment>`'s callees without a contract elsewhere (x86-64)

The contracts of the functions `walk::<Segment>` calls that no other module states, as the
hypotheses of its proof (`Execute/SegWalk/Pieces.lean` lists every callee):

| callee | contract | model |
|---|---|---|
| `ExecError::new(out, program, pc, &fault)` | `ExecErrorNewSpec` | an error owning its site's `String` (proved: `ErrNew.execErrorNew_spec`) |
| `walk::<Mem>::{closure#20}(out, program, pc, &cells, c)` | `KeccakFaultSpec` | `ExecError::new` of `KeccakInput { cell: cells[c] }` |
| `Segment::over(self, c)` | `OverSpec` | `SegMem.over` |
| `Segment::spread(self, c, &v)` | `SpreadSpec` | `SegMem.spread` |
| `Segment::link(self, a, b)` | `LinkSpec` | `SegMem.link` |
| `heap_base::<Segment>(out, self, cell, what)` | `HeapBaseSpec` | `heapBaseS` (proved: `HeapBase.heap_base_spec`) |
| `walk::<Segment>::{closure#17}(out, self, what, cell)` | `ReadKSpec` | `Machine.read`, then `inK` |
| `isa::keccak_input(out, flags, &reads)` | `KeccakInputSpec` | `keccakInputOf` |
| `isa::place_value(out, prior, &lanes, o)` | `PlaceValueSpec` | `placeValue` |

A function on the segment is a call on its machine (`SegCallPre`, `SegCallPost`,
`Execute/SegWalk/Held.lean`) that steps the model's `SegMem GPow`. Each contract is a
`SpecOrStop` over the stack `S` its proof needs; a panic or an allocation failure ends the run at a
stop entry (`KeccakInputSpec` always returns: a `Spec`; `PlaceValueSpec` stops only at a failed allocation: a
`SpecOrAbort`, `Runtime/AllocAbort.lean`'s). The faults' bytes
(`enum Fault`, 72 bytes): the tag (`u32`) at `0`, `2` `NotInK`, `3` `NotAGPower`, `5` `Witness`,
`9` `KeccakInput` (its cell, `u32`, at `4`); a `Result<_, Fault>`'s `Ok` is the tag's niche
`u32::MAX`. An `ExecError` (104 bytes): the site's `String` at `0`, the fault at `24`, the pc
(`u32`) at `96`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute (lineTemplateLabel ErrBytesAt ErrConstsAt)
open ProverAsm.Model.Execute (Fault heapBaseS inK keccakInputOf placeValue keccakFill placeFillsOf)
open ProverAsm.Statement.Keccak (wordsBytes)
open ProverAsm.Statement (TablesAt)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Shim (SpecOrAlloc)

@[expose] public section

/-! ## Labels -/

/-- `ExecError::new`. -/
def execErrorNewLabel : Label :=
  "_RNvMs2_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_9ExecError3new"
/-- `walk::<Mem>::{closure#20}`, `KECCAK`'s fault (`execute.rs:1427`), which `walk::<Segment>`
shares. -/
def keccakFaultLabel : Label :=
  "_RNCINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB4_3MemEsi_0B8_"
/-- `Segment::over`. -/
def overLabel : Label :=
  "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB4_7Segment4over"
/-- `Segment::spread`. -/
def spreadLabel : Label :=
  "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB4_7Segment6spread"
/-- `Segment::link`. -/
def linkLabel : Label :=
  "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB4_7Segment4link"
/-- `heap_base::<Segment>`. -/
def heapBaseLabel : Label :=
  "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute9heap_baseNtNtB4_8segments7SegmentEB6_"
/-- `walk::<Segment>::{closure#17}`, `JUMP`'s read (`execute.rs:1373`). -/
def readKLabel : Label :=
  "_RNCINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtNtB6_8segments7SegmentEsf_0B8_"
/-- `isa::keccak::keccak_input`. -/
def keccakInputLabel : Label := "_RNvNtCsd8h9mZOP97a_3isa6keccak12keccak_input"
/-- `isa::keccak::place_value`. -/
def placeValueLabel : Label := "_RNvNtCsd8h9mZOP97a_3isa6keccak11place_value"
/-- `RawVec<Lanes>::grow_one`, `lean_vm_core`'s (200-byte elements aligned to `8`): `KECCAK`'s push
on `keccak_steps` in both `walk::<Mem>` and `walk::<Segment>`. -/
def lanesGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecAyj19_E8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-! ## Arguments and results -/

/-- A register's low 32 bits, as a `u32` argument. -/
def u32Arg (m : MachineData) (r : Reg64) : Nat := ((reg m r).setWidth 32).toNat

/-- An `ExecError`'s bytes. -/
def errBytes : Nat := 104

/-- A `Fault`'s bytes. -/
def faultBytes : Nat := 72

/-- **A call writing a result to `out` of `n` bytes**: data memory that does not wrap around,
apart from the stack and the runtime's GOT slots, not the runtime's. -/
def OutOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (out : BitVec 64) (n : Nat) :
    Prop :=
  Mapped m.dmem out n ∧ NoWrap out n ∧ NotOwned σ [(out, n)] ∧ GotApart out n ∧
    Apart out n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- **The `ExecError` at `out` was made from the fault bytes `f`** at `pc`: its site a `String`
of capacity below `2^63` (`ErrAt`'s), which owns the new block `eb` unless of capacity `0`; the
fault's 72 bytes `f` at `24`; the pc at `96`. -/
def NewErrAt (d : DataMem) (out : BitVec 64) (f : Nat → Option UInt8) (pc : Nat) (eb : List Region) :
    Prop :=
  ∃ cap ptr : Nat, WordAt d out 8 cap ∧ cap < 2 ^ 63 ∧ WordAt d (out + 8#64) 8 ptr ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)])) ∧
    (∀ i < faultBytes, d.get? (out + BitVec.ofNat 64 (24 + i)) = f i) ∧
    WordAt d (out + 96#64) 4 pc

/-- **`ExecError::new`'s postcondition**, the fault's bytes `f`: memory changed only in the
result, which the runtime does not take; the new site `String`'s block `eb` handed out and live;
the hole left alone (`HoleKept`). -/
def ErrNewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Nat → Option UInt8)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ' (InRange (reg m .rdi) errBytes) m m' ∧
    NotOwned σ' [(reg m .rdi, errBytes)] ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧ LiveSwap σ σ' [] eb ∧
    HandedAll S σ σ' m m' eb ∧ HoleKept m m'

/-! ## `ExecError::new` and `KECCAK`'s fault -/

/-- `alloc::fmt::format::format_inner`, the standard library's `format!`. -/
def formatInnerLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-- `<&T as Display>::fmt` at `T = str`, `format!`'s formatter of a `&str` argument. -/
def strDisplayLabel : Label :=
  "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier"

/-- `<u32 as Display>::fmt`. -/
def u32DisplayLabel : Label := "_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt"

/-- **`n` bytes at `a` a call reads**, besides its result at `out` (24 bytes): data memory that does
not wrap around; each byte none of the runtime's, off the call's stack and its return address, and
not the result's. Stated byte by byte, so that an empty range (a `&str` of length `0`) may lie
anywhere. -/
def ReadOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (out : BitVec 64) (r : Region) :
    Prop :=
  Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
    ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange out 24 (r.1 + BitVec.ofNat 64 i)

/-- `format_inner(out, template, args)`'s precondition for `format!("{} (line {})", name, line)`
(RDI, RSI, RDX), with `S` bytes of stack and the runtime at `σ`: the direction flag clear, RSP
`8` modulo `16`; RSI the template at `lineTemplateLabel`, its bytes `errConsts`' (`ErrBytesAt`);
RDX, even (an odd RDX is `format_inner`'s mark of a template without arguments,
`ProverAsm/Contract/Runtime/Format.lean`), two arguments of 16 bytes each, a value's address and its
formatter's: the first's value a
`&str` (its pointer `q` and length `sl < 2^63`), formatted by `strDisplayLabel`, the second's a
`u32`, formatted by `u32DisplayLabel`; RDI the 24 bytes of the returned `String` (`OutOk`);
every byte the call reads `ReadOk`, those of `format_inner`'s two constants (`fmtConstRegions`, whose bytes
`errConsts` holds) included. -/
def SiteFormatPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let a := reg m .rdx
  ∃ ps pn q sl : Nat, RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ a.toNat % 2 = 0 ∧
    reg m .rsi = addrOf lineTemplateLabel ∧ ErrBytesAt m.dmem ∧
    WordAt m.dmem a 8 ps ∧ WordAt m.dmem (a + 8#64) 8 (addrOf strDisplayLabel).toNat ∧
    WordAt m.dmem (a + 16#64) 8 pn ∧ WordAt m.dmem (a + 24#64) 8 (addrOf u32DisplayLabel).toNat ∧
    WordAt m.dmem (BitVec.ofNat 64 ps) 8 q ∧ WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl ∧
    sl < 2 ^ 63 ∧ OutOk σ m S (reg m .rdi) 24 ∧
    ∀ r ∈ [(reg m .rsi, 13), (a, 32), (BitVec.ofNat 64 ps, 16), (BitVec.ofNat 64 q, sl),
      (BitVec.ofNat 64 pn, 4)] ++ fmtConstRegions, ReadOk σ m S (reg m .rdi) r

/-- **A new `String`'s words at `out`**: its capacity below `2^63` at `0` and its pointer at `8`;
it owns the block `eb`, none for capacity `0`. Its content is not stated. -/
def NewStringAt (d : DataMem) (out : BitVec 64) (eb : List Region) : Prop :=
  ∃ cap ptr : Nat, WordAt d out 8 cap ∧ cap < 2 ^ 63 ∧ WordAt d (out + 8#64) 8 ptr ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)]))

/-- `format_inner`'s postcondition: memory changed only in the result, which the runtime does not
take, the runtime's memory, the stack and what was unmapped; the result a new `String`
(`NewStringAt`), its block, if any, handed out and live; the direction flag clear; the hole left
alone (`HoleKept`). -/
def SiteFormatPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    NotOwned σ' [(reg m .rdi, 24)] ∧ NewStringAt m'.dmem (reg m .rdi) eb ∧ LiveSwap σ σ' [] eb ∧
    HandedAll S σ σ' m m' eb ∧ HoleKept m m'

/-- **`format_inner`'s contract on `format!("{} (line {})", name, line)`**, standard library code
(`alloc::fmt`) left as a contract, as lane A's `FormatSpec` on `format!("{}_{}", s, n)`: a fresh
`String`; its content is not assumed. A failed allocation ends at a stop entry. An instance of
`FormatInnerSpec` (`Execute/FormatOf.lean`). -/
def SiteFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! formatInnerLabel) (SiteFormatPre rt S σ) (SiteFormatPost rt S σ)

/-- **The program's sites' bytes are a call's to read**: none of the runtime's, none of the call's
stack or its return address. -/
def SitesOff [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  ∀ q, sitesFoot m.dmem p q → ¬ σ.own q ∧ ¬ scratchRet m S q

/-- A byte of the sites' header (the 40 bytes from `p + 32`) by its offset from `p`. -/
theorem sites_hdr_off (p : BitVec 64) {k o j : Nat} (hk : k = 32 + o) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 j = p + 32#64 + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hk,
    Nat.add_assoc]

/-- **The program's sites' bytes in `d'`** are their bytes in `d`, where memory agrees on these. -/
theorem sitesFoot_of_agree {d d' : DataMem} {p q : BitVec 64}
    (hag : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) (h : sitesFoot d' p q) :
    sitesFoot d p q := by
  rcases h with h | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩
  · exact .inl h
  have back : ∀ {a : BitVec 64} {v : Nat}, WordAt d' a 8 v →
      (∀ j < 8, sitesFoot d p (a + BitVec.ofNat 64 j)) → WordAt d a 8 v := fun hw hf ↦
    hw.of_agree fun j hj ↦ (hag _ (hf j hj)).symm
  have hdr : ∀ {k o : Nat}, k = 32 + o → o + 8 ≤ 40 → ∀ j < 8,
      sitesFoot d p (p + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    fun hk ho j hj ↦ .inl ⟨_, by omega, sites_hdr_off p hk⟩
  have hfp' := back hfp (hdr (o := 0) rfl (by omega))
  have hfl' := back hfl (hdr (o := 8) rfl (by omega))
  have hlp' := back hlp (hdr (o := 24) rfl (by omega))
  have hll' := back hll (hdr (o := 32) rfl (by omega))
  refine .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', ?_⟩
  rcases h with h | h | ⟨i, hi, h | h | ⟨sp, sl, hsp, hsl, hj⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, hi, .inl h⟩)
  · exact .inr (.inr ⟨i, hi, .inr (.inl h)⟩)
  · refine .inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, back hsp fun j hj ↦ ?_, back hsl fun j hj ↦ ?_,
      hj⟩)⟩)
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', .inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)⟩
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll',
        .inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)⟩

/-- **`ExecError::new`'s precondition** (RDI, RSI, EDX, RCX): `out`'s 104 bytes (`OutOk`); the
fault's 72 bytes data memory apart from `out` and a `ConstArea` (none of the runtime's, off the
stack), so that they stay what the error copies; the program's sites (`SitesAt`) and their bytes
(`SitesOff`); the strings it reads (`ErrConstsAt`). -/
def ErrNewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    OutOk σ m S (reg m .rdi) errBytes ∧ Mapped m.dmem (reg m .rcx) faultBytes ∧
    ConstArea σ m S (reg m .rcx) faultBytes ∧
    Apart (reg m .rcx) faultBytes (reg m .rdi) errBytes ∧ SitesAt m.dmem (reg m .rsi) ∧
    SitesOff σ m S (reg m .rsi) ∧ ErrConstsAt σ m S

/-- **`ExecError::new(out, program, pc, &fault)`** (RDI, RSI, EDX, RCX, `execute.rs:214`): `out`'s
104 bytes the error (`NewErrAt`) of the program's site at `pc` and the 72 bytes of `fault`
(`ErrNewPre`, `ErrNewPost`). -/
def ExecErrorNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! execErrorNewLabel) (ErrNewPre rt S σ)
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

/-- `KeccakInput { cell }`'s bytes: the tag `9`, the cell at `4`; the rest is padding. -/
def keccakFaultBytes (cell : Nat) (i : Nat) : Option UInt8 :=
  if i < 4 then some (UInt8.ofNat (9 / 256 ^ i))
  else if i < 8 then some (UInt8.ofNat (cell / 256 ^ (i - 4)))
  else none

/-- **The program's sites at `p` survive writes to a call's stack** (the `S` bytes below RSP and the
return address): they hold in every memory that agrees with `d` elsewhere. A caller that writes its
frame before calling `ExecError::new` needs this, not `SitesAt` alone. -/
def SitesOffStack (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  ∀ d' : DataMem, (∀ q, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q → d'.get? q = m.dmem.get? q) →
    SitesAt d' p

/-- **`{closure#20}(out, program, pc, &cells, c)`** (RDI, RSI, EDX, RCX, R8; `execute.rs:1427`):
the error of `KeccakInput { cell: cells[c] }` (`cells` 17 `u32`s), as `ExecError::new` makes it;
`c ≤ 16`, the cell's 4 bytes apart from the stack; the program's sites (`SitesOffStack`, and their
bytes `SitesOff`) and the strings `ExecError::new` reads (`ErrConstsAt`), as its precondition
asks; the result not the runtime's after, the hole left alone (`HoleKept`). Only the fault's first 8
bytes are stated. -/
def KeccakFaultSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (cell : Nat), ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! keccakFaultLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      OutOk σ m S (reg m .rdi) errBytes ∧ (reg m .r8).toNat ≤ 16 ∧
      WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 cell ∧
      NoWrap (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 ∧
      Apart (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4
        (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
      SitesOffStack m S (reg m .rsi) ∧ SitesOff σ m S (reg m .rsi) ∧ ErrConstsAt σ m S)
    (fun m m' ↦ m'.df = false ∧ ∃ σ' eb f, RtPost rt S σ σ' (InRange (reg m .rdi) errBytes) m m' ∧
      NotOwned σ' [(reg m .rdi, errBytes)] ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧
      (∀ i < 8, f i = keccakFaultBytes cell i) ∧ LiveSwap σ σ' [] eb ∧ HandedAll S σ σ' m m' eb ∧
      HoleKept m m')

/-! ## The segment's functions -/

/-- **A call on the segment writing a result to `out` of `n` bytes** (`OutOk`): apart from the
machine's regions and from its empty tables' static groups, and off `TABLE`, which the call may
build. -/
def SegOutOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (sa ga pgt : BitVec 64)
    (n : Nat) (pg : Nat → BitVec 64) (h : SegHdrs) (gh : GPowHdr) (t : GPow)
    (tb : Option GPowHdr) (out : BitVec 64) (len : Nat) : Prop :=
  OutOk σ m S out len ∧ (∀ r ∈ segRegions sa ga pgt n pg h gh t, Apart out len r.1 r.2) ∧
    OffTable tb [(out, len)] ∧ ∀ c ∈ emptyCtrls h, Apart out len c 16

/-- **`Segment::over(self, c)`** (RDI, ESI, `segments.rs:545`): the model's `over`; RAX the
overlay cell's address, the bucket of `c` (`48` bytes, the cell at `8`), which holds the cell
`over` gives. -/
def OverSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! overLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m)
    (fun m m' ↦ let r := s.over (u32Arg m .rsi)
      SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb r.2 (fun _ ↦ False)
        (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
          h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
          CellAt m'.dmem (reg m' .rax) r.1) m m')

/-- **`Segment::spread`'s arguments besides the segment** at `sa`: the word `v` at RDX, which the call
reads again after each of its own calls, so its 24 bytes are none of the runtime's, off the callees'
stack, and apart from the machine's regions and from `TABLE` and its blocks; and the segment's own
cells in its `n` pages, so that no store is to a cell without a page (`segments.rs:539`). -/
def SpreadArgs [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (sa ga pgt : BitVec 64)
    (n : Nat) (pg : Nat → BitVec 64) (h : SegHdrs) (s : SegMem GPow) (gh : GPowHdr)
    (tb : Option GPowHdr) (v : E) : Prop :=
  WordE m.dmem (reg m .rdx) v ∧
    (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart (reg m .rdx) 24 r.1 r.2) ∧
    ConstArea σ m S (reg m .rdx) 24 ∧ OffTable tb [(reg m .rdx, 24)] ∧
    ∀ t, s.own t = true → t < pageCells * n

/-- **`Segment::spread(self, c, &v)`** (RDI, ESI, RDX, `segments.rs:606`): the model's `spread`
(`SpreadArgs`), or a stop `Stp`: `spread` stops itself only where its first allocation fails, else
where a callee stops. -/
def SpreadSpecIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb (v : E) (m : MachineData),
    SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m ∧
      SpreadArgs σ m S (reg m .rdi) ga pgt n pg h s gh tb v →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb (s.spread (u32Arg m .rsi) v)
        (fun _ ↦ False) (fun _ _ ↦ True) m st.data) ∨ Stp st) ⟨m, Kraken.label! spreadLabel⟩

/-- `Segment::spread`'s contract with any stop (`SpreadSpecIn`). -/
def SpreadSpec [Host] (rt : Runtime) (S : Nat) : Prop := SpreadSpecIn AtStop rt S

/-- **`Segment::link(self, a, b)`** (RDI, ESI, EDX, `segments.rs:617`): the model's `link`. -/
def LinkSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! linkLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rdi) h s pg pgt ga n gh tb m)
    (fun m m' ↦ SegCallPost rt S σ (reg m .rdi) h s pg pgt ga n gh tb
      (s.link (u32Arg m .rsi) (u32Arg m .rdx)) (fun _ ↦ False) (fun _ _ ↦ True) m m')

/-- **`heap_base::<Segment>(out, self, cell, what)`** (RDI, RSI, EDX, RCX:R8; `execute.rs:744`),
into the `Result<u32, Fault>`'s 72 bytes at `out`: the model's `heapBaseS`. `Ok(b)` is the niche
`u32::MAX`, then `b`; an error is a fault `NotInK` (`2`) or `NotAGPower` (`3`), and the machine
is then some state the walk does not go on from, its rows and its owned ranges the entry's:
`heap_base` reads and observes cells and `g_log` may give the segment up or record an event, but
it records no row and takes no range. -/
def HeapBaseSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! heapBaseLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rsi) h s pg pgt ga n gh tb m ∧
      SegOutOk σ m S (reg m .rsi) ga pgt n pg h gh s.mem.g tb (reg m .rdi) faultBytes)
    (fun m m' ↦
      let post (s' : SegMem GPow) (ret : MachineData → Prop) :=
        SegCallPost rt S σ (reg m .rsi) h s pg pgt ga n gh tb s' (InRange (reg m .rdi) faultBytes)
          (fun _ ↦ ret) m m'
      match heapBaseS (M := SegMem GPow) (u32Arg m .rdx) s with
      | .ok (b, s') => post s' fun m' ↦
          WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg m .rdi + 4#64) 4 b
      | .error _ => ∃ s', s'.seg.rows = s.seg.rows ∧ s'.seg.own = s.seg.own ∧
          post s' fun m' ↦ ∃ t, WordAt m'.dmem (reg m .rdi) 4 t ∧ (t = 2 ∨ t = 3))

/-- **`{closure#17}(out, self, what, cell)`** (RDI, RSI, RDX:ECX, R8D; `execute.rs:1373`),
`JUMP`'s read into the `Result<(F64, u32), Fault>` at `out` (32 bytes stated: the tag at `0`, the
value at `8`, the count at `16`): the model's `read` of the cell, then `inK`; `Ok` is the niche
`u32::MAX`, an error the fault `NotInK` (`2`). The read's count (`u32`) and `nbump` (`u8`) do not
wrap: the model's are `Nat`s. -/
def ReadKSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! readKLabel)
    (fun m ↦ SegCallPre rt S σ (reg m .rsi) h s pg pgt ga n gh tb m ∧
      SegOutOk σ m S (reg m .rsi) ga pgt n pg h gh s.mem.g tb (reg m .rdi) faultBytes ∧
      s.seg.nbump + 1 < 2 ^ 8 ∧ (s.slot (u32Arg m .r8)).1.count + 1 < 2 ^ 32)
    (fun m m' ↦ let r := s.read (u32Arg m .r8)
      SegCallPost rt S σ (reg m .rsi) h s pg pgt ga n gh tb r.2.2 (InRange (reg m .rdi) faultBytes)
        (fun _ m' ↦ match inK r.1 with
          | .ok k => WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧
              WordAt m'.dmem (reg m .rdi + 8#64) 8 k.lane.toNat ∧
              WordAt m'.dmem (reg m .rdi + 16#64) 4 r.2.1
          | .error _ => WordAt m'.dmem (reg m .rdi) 4 2) m m')

/-! ## `KECCAK`'s input and placed write -/

/-- **The flags' word** (`KeccakFlags` by value in RSI): `in_odd` byte `0`, `val` byte `2`, the
bits `keccak_input` reads. -/
def FlagsArg (w : BitVec 64) (fl : KeccakFlags) : Prop :=
  (w.setWidth 8).toNat = fl.odd.toNat ∧ ((w >>> 16).setWidth 8).toNat = fl.val.toNat

/-- **The 17 cells' limbs at `a`** (`[[u64; 2]; 17]`): cell `c`'s at `16 c`, `16 c + 8`. -/
def LimbsAt (d : DataMem) (a : BitVec 64) (rs : List (K × K)) : Prop :=
  ∀ c (hc : c < rs.length), WordAt d (a + BitVec.ofNat 64 (16 * c)) 8 rs[c].1.lane.toNat ∧
    WordAt d (a + BitVec.ofNat 64 (16 * c + 8)) 8 rs[c].2.lane.toNat

/-- `keccak_input`'s result's bytes (`Result<([u64; 25], u64), usize>`). -/
def inputBytes : Nat := 216

/-- **`keccak_input(out, flags, &reads)`** (RDI, RSI, RDX; `keccak.rs:117`), 17 reads: memory
changed only in the result, the hole left alone (`HoleKept`); `Ok` (tag `0` at `0`) of `keccakInputOf`'s lanes at `8` and of the
`fill` (`keccak.rs:121-125`, the read limb that holds no lane: `keccakFill`) at `208`, or `Err`
(tag `1`) of a cell's index, below 17, at `8`, where `keccakInputOf` has none. (`walk::<Mem>`'s
`KECCAK` copies the fill from `672(%rsp)`, its result's `208`, to `2072(%rsp)` for the row.) The reads'
272 bytes are, as the result, data memory off the stack and not the runtime's (`OutOk`): both callers have
them in their frames. The call allocates nothing and its bounds check never fails, so it always returns. -/
def KeccakInputSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (fl : KeccakFlags) (reads : List (K × K)), Spec (Kraken.label! keccakInputLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ OutOk σ m S (reg m .rdi) inputBytes ∧
      FlagsArg (reg m .rsi) fl ∧ reads.length = 17 ∧ OutOk σ m S (reg m .rdx) (16 * 17) ∧
      LimbsAt m.dmem (reg m .rdx) reads ∧
      Apart (reg m .rdx) (16 * 17) (reg m .rdi) inputBytes)
    (fun m m' ↦ m'.df = false ∧ RtPost rt S σ σ (InRange (reg m .rdi) inputBytes) m m' ∧
      HoleKept m m' ∧ match keccakInputOf fl reads with
      | some lanes => WordAt m'.dmem (reg m .rdi) 8 0 ∧
          (∀ l (hl : l < 25), WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 (8 + 8 * l)) 8
            (lanes[l]'hl).toNat) ∧
          WordAt m'.dmem (reg m .rdi + 208#64) 8 (keccakFill fl reads).lane.toNat
      | none => WordAt m'.dmem (reg m .rdi) 8 1 ∧
          ∃ c < 17, WordAt m'.dmem (reg m .rdi + 8#64) 8 c)

/-- `place_value`'s result's bytes (`(Vec<[u64; 2]>, [u64; 4])`). -/
def placedBytes : Nat := 56

/-- The ranges `place_value` reads besides `prior`: the lanes (`200` bytes) and its pools. -/
def placeValueReads [Kraken.Labels] (lanes : BitVec 64) : List Region :=
  (lanes, 200) :: placeValueTables.map fun t ↦ (addrOf t.1, t.2.length)

/-- **`place_value(out, prior, &lanes, o)`** (RDI, RSI:RDX, RCX, R8; `keccak.rs:153`), `o = 2 c`:
the cells `placeValue` gives, a new `Vec<[u64; 2]>` at `out` (its block, if any, handed out and
live), and the fills `[fill_b, part_b, part_a, fill_a]` (`keccak.rs:158-172`, `placeFillsOf`) at
`out + 24`; memory changed only in the result, none of it the runtime's. (`walk::<Mem>`'s `KECCAK` copies the fills from `488(%rsp)`, its result's
`24`, to `2176(%rsp)` for the row.)

`prior` holds the placed cells, `(2 c + 35) >> 4` of them (`placed_cells`), so the length assert
(`keccak.rs:155`) never fails; a failed allocation is a stop. The call reads `prior`, the lanes and
its pools (`placeValueTables`, `TablesAt`), each `ReadOk` and apart from the result.
`.LCPI195_0`, read by an aligned move, is 32-byte aligned (`tableAlign`). The run stops only where
an allocation fails (`SpecOrAbort`), and leaves the hole alone (`HoleKept`). -/
def PlaceValueSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (prior : List (K × K)) (lanes : KeccakState) (c : Fin 8),
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! placeValueLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      OutOk σ m S (reg m .rdi) placedBytes ∧
      (reg m .rdx).toNat = prior.length ∧ LimbsAt m.dmem (reg m .rsi) prior ∧
      (∀ l (hl : l < 25), WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (8 * l)) 8 (lanes[l]'hl).toNat) ∧
      (reg m .r8).toNat = 2 * c.val ∧ prior.length = (2 * c.val + 35) / 16 ∧
      ReadOk σ m S (reg m .rdi) (reg m .rsi, 16 * prior.length) ∧
      (∀ r ∈ placeValueReads (reg m .rcx), ReadOk σ m S (reg m .rdi) r ∧
        Apart (reg m .rdi) placedBytes r.1 r.2) ∧
      TablesAt m S placeValueTables)
    (fun m m' ↦ m'.df = false ∧ ∃ (σ' : RtState) (hv : VecHdr), let ws := placeValue prior lanes c
      RtPost rt S σ σ' (InRange (reg m .rdi) placedBytes) m m' ∧
      NotOwned σ' [(reg m .rdi, placedBytes)] ∧ VecHdrAt m'.dmem (reg m .rdi) hv ws.length ∧
      LimbsAt m'.dmem hv.ptr ws ∧
      (∀ i (hi : i < 4), WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8
        (placeFillsOf prior (2 * c.val))[i].toNat) ∧
      LiveSwap σ σ' [] (hv.block 16) ∧ HandedAll S σ σ' m m' (hv.block 16) ∧ HoleKept m m')

end

end ProverX64V3Clmul.Execute.SegWalk
