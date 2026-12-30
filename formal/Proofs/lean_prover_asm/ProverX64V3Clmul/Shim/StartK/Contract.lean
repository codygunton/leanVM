module

public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Shim.ProgramNew.Contract
import ProverAsm.Heavy

/-!
# `start`'s contract with the statics it writes (x86-64)

`start` writes statics besides its slot and the output's words: `RandomState::new` counts up the thread's `KEYS` on each call, its first use on a thread draws them
(`hrkWrites`), and `Program::new` builds `g_pow`'s `TABLES` if no call has. `startWrites` lists them. By inspection of the code, a contract whose frame names none of
them (`StartSpec` at `fun _ ↦ False`) does not describe `start`.

This module is beside `Shim/Start/Statics.lean` and `Shim/Contracts.lean`, whose definitions keep their text. Its namespace `StartK` has its own `startRo`,
`staticRegions`, `StaticsContent` and `StartStatics`, which name more data than the ones there.

- `StartPreK`: `StartPre` with what the statics need. `StartPostK`: the return, with what the call leaves of the live blocks, of `TABLES`, of the random statics and of
  the hole. `StartSpecK`: the contract; its only stop is an allocation failure.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion)

@[expose] public section

/-! ## The read-only data -/

/-- The read-only regions of `StartStatics` besides `Program::new`'s and `KEYS`' `tls_index`. -/
def startRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! hintsJtLabel).toBitVec, 64), ((Kraken.label! ".LJTI18_0").toBitVec, 64),
    ((Kraken.label! ".LJTI18_1").toBitVec, 64),
    ((Kraken.label! ".LJTI12_0").toBitVec, 64),
    ((Kraken.label! ProgramNew.compiledDropJt.1).toBitVec, 4 * ProgramNew.compiledDropJt.2.length),
    ((Kraken.label! ProverX64V3Clmul.Shim.DecodeOp.tableLabel).toBitVec, 24),
    ((Kraken.label! utf8WidthLabel).toBitVec, 256), ((Kraken.label! emptyTableLabel).toBitVec, 32),
    ((Kraken.label! emptyGroupLabel).toBitVec, 16)] ++
  ProgramNew.jumpTables.map (fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ++
  HashTable.poolRegions (rehashPools ++ insertPools ++ decodeHintPools)

/-- **Every region of the data `start` and its callees read**: `startRo`, `TABLES`, its
initializer's vtable slot, `KEYS`' `tls_index` (which `RandomState::new`'s keys read through), `clmul`'s and
`keccak_f`'s tables. -/
def staticRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  startRo ++ [ProgramNew.tablesRegion, (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64, 8),
      (addrOf keysTlsIndexLabel, 16)] ++
    tableRegions Bus.clmulRodata ++ tableRegions Keccak.keccakFTables

/-- **What the data hold**, the runtime at `σ`: `TABLES` built or not (`GPowTablesAt`), its
initializer's vtable, `clmul`'s and `keccak_f`'s tables; the jump tables (`decode_op`'s for every
placement of its code, `Program::new`'s); the width table, the pools and the empty table. -/
def StaticsContent [Host] (σ : RtState) (d : DataMem) : Prop :=
  Build.X64.GPowTablesAt σ d ∧ Build.X64.GPowInitVtableAt d ∧
    (∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], ∀ t ∈ ts, TableDataAt d t) ∧
    HintsJtAt d ∧ RelJtAt d ".LJTI18_0" decodeHintJt ∧ RelJtAt d ".LJTI18_1" decodeHintErrJt ∧
    RelJtAt d ".LJTI12_0" rhintDropJt ∧
    RelJtAt d ProgramNew.compiledDropJt.1 ProgramNew.compiledDropJt.2 ∧
    (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k →
      ProverX64V3Clmul.Shim.DecodeOp.TableAt d k) ∧
    (∀ t ∈ ProgramNew.jumpTables, RelJtAt d t.1 t.2) ∧
    TableDataAt d (utf8WidthLabel, utf8WidthBytes) ∧
    HashTable.PoolsAt d (rehashPools ++ insertPools ++ decodeHintPools) ∧ EmptyTableAt d

/-- **The statics `start` and its callees read in memory `d`**: `staticRegions` and `TABLES`'
buffers (`gPowBlocks`, none until `TABLES` is built). -/
abbrev staticsIn [Kraken.Labels] (d : DataMem) : List (BitVec 64 × Nat) :=
  staticRegions ++ Build.X64.gPowBlocks d

/-- **The read-only data `start` and its callees read**, the runtime at `σ`, apart from the stack
`stk` and the caller's objects `objs`: what they hold (`StaticsContent`), in any memory that agrees
on their regions and on `TABLES`' buffers (`staticsIn`); no byte of those in `stk` or an object,
each not wrapping around and apart from the GOT slots; each data memory and none of the runtime's.
-/
def StartStatics [Host] (σ : RtState) (d : DataMem) (stk : BitVec 64 × Nat)
    (objs : List (BitVec 64 × Nat)) : Prop :=
  StaticsContent σ d ∧ (∀ d', AgreeOn d d' (staticsIn d) → StaticsContent σ d') ∧
    (∀ r ∈ staticsIn d, NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2,
      ¬ InRange stk.1 stk.2 (r.1 + BitVec.ofNat 64 i) ∧
      ∀ o ∈ objs, ¬ InRange o.1 o.2 (r.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ staticsIn d, Mapped d r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- `TABLES`' region is one of `staticRegions`. -/
theorem tablesRegion_mem [Kraken.Labels] : ProgramNew.tablesRegion ∈ staticRegions := by
  simp [staticRegions]

/-- **`TABLES`' buffers** in memory that agrees on `TABLES`' 56 bytes: the same. -/
theorem gPowBlocks_congr [Kraken.Labels] {d d' : DataMem}
    (h : ∀ i < 56, d'.get? (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 i) =
      d.get? (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 i)) :
    Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d := by
  have hw : ∀ o n, o + n ≤ 56 → wordOf d' (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 o) n =
      wordOf d (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 o) n := by
    intro o n hon
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
  have hb : wordOf d' (addrOf Build.X64.gPowTablesLabel + 48#64) 4 =
      wordOf d (addrOf Build.X64.gPowTablesLabel + 48#64) 4 := hw 48 4 (by omega)
  have hk : ∀ k ∈ List.range 2,
      (BitVec.ofNat 64 (wordOf d' (Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d' (Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k)) 8) =
      (BitVec.ofNat 64 (wordOf d (Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k)) 8) := fun k hk ↦ by
    have := List.mem_range.mp hk
    rw [show Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k + 8) =
        ProgramNew.tablesRegion.1 + BitVec.ofNat 64 (24 * k + 8) from rfl,
      show Commit.off (addrOf Build.X64.gPowTablesLabel) (24 * k) =
        ProgramNew.tablesRegion.1 + BitVec.ofNat 64 (24 * k) from rfl,
      hw _ 8 (by omega), hw _ 8 (by omega)]
  unfold Build.X64.gPowBlocks
  dsimp only
  rw [hb]
  split
  · exact List.map_congr_left hk
  · rfl

/-- **The data kept across writes elsewhere**: in memory `d'` that agrees with `d` outside the
stack `stk`, with a smaller stack `stk'` and objects `objs'` each inside `stk` or one of `objs`. -/
theorem StartStatics.frame [Host] {σ : RtState} {d d' : DataMem} {stk stk' : BitVec 64 × Nat}
    {objs objs' : List (BitVec 64 × Nat)} (h : StartStatics σ d stk objs)
    (hd : ∀ p, ¬ InRange stk.1 stk.2 p → d'.get? p = d.get? p)
    (hstk : ∀ p, InRange stk'.1 stk'.2 p → InRange stk.1 stk.2 p)
    (hobj : ∀ o' ∈ objs', ∀ p, InRange o'.1 o'.2 p →
      InRange stk.1 stk.2 p ∨ ∃ o ∈ objs, InRange o.1 o.2 p) :
    StartStatics σ d' stk' objs' := by
  obtain ⟨-, hc, hr, hown⟩ := h
  have hag : AgreeOn d d' (staticsIn d) := fun r hr' i hi ↦ hd _ ((hr r hr').2.2 i hi).1
  have hgb : Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d :=
    gPowBlocks_congr fun i hi ↦ hag _ (List.mem_append_left _ tablesRegion_mem) i hi
  unfold StartStatics staticsIn
  rw [hgb]
  refine ⟨hc d' hag, fun d'' h'' ↦ hc d'' fun r hr' i hi ↦ (h'' r hr' i hi).trans (hag r hr' i hi),
    fun r hr' ↦ ?_, fun r hr' ↦ ⟨fun i hi ↦ ?_, (hown r hr').2⟩⟩
  · obtain ⟨hnw, hgot, hi⟩ := hr r hr'
    refine ⟨hnw, hgot, fun i hlt ↦ ⟨fun hin ↦ (hi i hlt).1 (hstk _ hin), fun o' ho' hin ↦ ?_⟩⟩
    rcases hobj o' ho' _ hin with hs | ⟨o, ho, hin'⟩
    · exact (hi i hlt).1 hs
    · exact (hi i hlt).2 o ho hin'
  · rw [hag r hr' i hi]
    exact (hown r hr').1 i hi

/-! ## `KEYS` and the draw of its keys -/

/-- **A thread-local's slot reached through `__tls_get_addr`**: the `tls_index` at `idx` (16 bytes)
is data memory with the offset `0` (local-dynamic: the code adds the variable's `@DTPOFF`), and the
`n` bytes of the variable at `slot` are data memory not wrapping around. -/
def TlsSlotAt (d : DataMem) (idx slot : BitVec 64) (n : Nat) : Prop :=
  Mapped d idx 16 ∧ WordAt d (idx + 8#64) 8 0 ∧ Mapped d slot n ∧ NoWrap slot n

/-- `KEYS` of the thread whose block of thread-local storage is at `tb` (24 bytes): its two keys at `0` and `8`, its state
byte at `16`. -/
def keysCell [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf keysDtpoffLabel

/-- What `RandomState::new`'s keys write besides the runtime's memory and the stack: the thread's
`KEYS` (24 bytes at `keysCell tb`) and the statics `hashmap_random_keys` writes (`hrkWrites`). -/
def keysRegions [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  (keysCell tb, 24) :: hrkWrites

/-- **`KEYS` holds this thread's keys**: its state byte is `1`, so that `RandomState::new` draws none and
`hashmap_random_keys` does not run. -/
def KeysDrawn [Kraken.Labels] (tb : BitVec 64) (d : DataMem) : Prop := WordAt d (keysCell tb + 16#64) 1 1

/-- **What `RandomState::new`'s keys need of the statics memory `SM`**, on the thread whose block of
thread-local storage is at `tb`: `KEYS` reached through its `tls_index` (`TlsSlotAt`), the index not
wrapping and off the call's stack; `KEYS` and `hrkWrites` (`keysRegions`) data memory, not
wrapping, apart from the GOT slots, inside `SM`, off the call's stack and none of the runtime's
memory; `StartStatics` kept by any memory that changes only there, in the runtime's memory, on
the stack or where `m` is not data memory; `KEYS` and `hrkWrites` apart from the statics
`start` reads (`staticsIn`); and what `hashmap_random_keys` reads and counts on (`RandomInit`: its statics hold valid
values, its vtable, GOT slots and jump tables are the image's), of which `KEYS` is no byte. -/
def KeysPre [Host] (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m : MachineData)
    (S : Nat) : Prop :=
  let idx := addrOf keysTlsIndexLabel
  TlsSlotAt m.dmem idx (keysCell tb) 24 ∧ NoWrap idx 16 ∧
    (∀ i < 16, ¬ scratchRet m S (idx + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ keysRegions tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
      ∀ i < r.2, SM (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
    (∀ σs stk objs, StartStatics σs m.dmem stk objs → ∀ d' : DataMem,
      (∀ p, ¬ (InRegions (keysRegions tb) p ∨ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone) →
        d'.get? p = m.dmem.get? p) →
      StartStatics σs d' stk objs) ∧
    (∀ p, InRegions (keysRegions tb) p → ¬ InRegions (staticsIn m.dmem) p) ∧
    RandomInit S σ m ∧ ∀ p, InRange (keysCell tb) 24 p → ¬ InRegions hrkRegions p

/-! ## The contract -/

/-- **The statics that `start` writes** on the thread whose block of thread-local storage is at `tb`: `TABLES`, `KEYS`,
and what `hashmap_random_keys` writes. -/
def startWrites [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) := tablesRegion :: keysRegions tb

/-- **What phase H's `Program::new` needs of a call of `start`** at `m`, the runtime at `σ`, with `S` bytes of stack:
RSP `8` modulo `16`, the stack off the live blocks, `TABLES` apart from them, from the read-only tables
`Program::new`'s callees read and from its initializer's vtable slot, and in the statics memory `SM`, which
`Program::new`'s `g_pow` writes; and the GOT slot of `__errno_location`, which `Once::call` loads. -/
def TailPre [Kraken.Labels] (SM : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (S : Nat) : Prop :=
  (rspOf m).toNat % 16 = 8 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ b ∈ σ.live, Apart b.1 b.2 ProgramNew.tablesRegion.1 56) ∧
    Commit.X64.RegionsApart [ProgramNew.tablesRegion] (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      (ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt]).map fun t ↦
        ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ∧
    Apart (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64) 8 ProgramNew.tablesRegion.1 56 ∧
    (∀ i < 56, SM (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 i)) ∧
    OnceErrnoSlot S m ∧ (∀ i < 8, ¬ σ.own (gotAddr "__errno_location" + BitVec.ofNat 64 i)) ∧
    Apart ProgramNew.tablesRegion.1 56 (gotAddr "__errno_location") 8

/-- **What `start` needs of the statics `SM` that it writes**, at a call `m` with the runtime at `σ`, `S` bytes of stack
and the thread's thread-local storage at `tb`: `RandomState::new`'s (`KeysPre`), `Program::new`'s (`TailPre`); and what
`hashmap_random_keys` only reads (`hrkReads`) is no byte of `SM`, of the slot or of the output's struct. -/
def StaticsPre [Host] (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m : MachineData) (S : Nat) : Prop :=
  KeysPre SM tb σ m S ∧ TailPre SM σ m S ∧
    ∀ p, InRegions hrkReads p → ¬ SM p ∧ ¬ InRange (reg m .rdi) 296 p ∧ ¬ InRange (reg m .rdx) 32 p

/-- **`start`'s precondition with the statics it writes**: `StartPre`, whose text is not changed; the read-only data in the form that `start`'s proof uses
(`StartStatics` of this file, also with `drop_glue::<CompiledProgram>`'s jump table and `KEYS`' `tls_index`); `SM` off these data; and `StaticsPre`. -/
def StartPreK [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (x : Input)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop :=
  StartPre rt S SM σ x R buf cap m ∧
    StartStatics σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m S) [(reg m .rdi, 296), (reg m .rdx, 32)] ∧
    (∀ p, SM p → ∀ r ∈ startRo, ¬ InRange r.1 r.2 p) ∧ StaticsPre SM tb σ m S

/-- **What `start` leaves of `TABLES`**, the runtime from `σ` at the call `m` to `σ'` at the return `m'`: built or not
(`GPowTablesAt`). Built at the call (its `Once` word `0`), its 56 bytes and its two buffers are as they were. Not built
(the word `3`), it is as it was, or built by this call: the word `0`, its two buffers live and handed out by the call. -/
def TablesLeft [Kraken.Labels] (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  Build.X64.GPowTablesAt σ' m'.dmem ∧
    (WordAt m.dmem (tablesRegion.1 + 48#64) 4 0 →
      AgreeOn m.dmem m'.dmem (tablesRegion :: Build.X64.gPowBlocks m.dmem)) ∧
    (WordAt m.dmem (tablesRegion.1 + 48#64) 4 3 → AgreeOn m.dmem m'.dmem [tablesRegion] ∨
      (WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
        ∀ b ∈ Build.X64.gPowBlocks m'.dmem, b ∈ σ'.live ∧ b ∉ σ.live ∧ Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2))

/-- **The blocks a success of `start` hands to its caller**, which the caller drops: the program's and the witness's, by the
slot `res`. -/
def startBlocks (d : DataMem) (res : BitVec 64) : List HeapBlock :=
  programBlocks d res ++ wBlocks d (fieldOf d res 28) (fieldOf d res 29) (fieldOf d res 27)

/-- **What `start` leaves for the calls after it**: every live block live, each new one handed out by the call (each byte
the runtime's or not data memory at the call) and named: a buffer of `TABLES`, or after a success a block of the program or of the witness (`startBlocks`). So a failure leaves no other block.
`TABLES` (`TablesLeft`), after a success (word `0` of the slot
`res` is not the niche) built, and its two buffers, which outlive the call, none of the blocks the caller drops
(`startBlocks`); the random statics valid, and unchanged where the
thread had its keys at the call (`KeysDrawn`); the hole left alone. -/
def StartLeaves [Kraken.Labels] (S : Nat) (tb : BitVec 64) (σ σ' : RtState) (res : BitVec 64) (m m' : MachineData) : Prop :=
  KeepsLive σ σ' ∧
    (∀ b ∈ σ'.live, b ∈ σ.live ∨ (∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
      (b ∈ Build.X64.gPowBlocks m'.dmem ∨ fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ b ∈ startBlocks m'.dmem res)) ∧
    TablesLeft S σ σ' m m' ∧
    (fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 → WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
      ∀ b ∈ Build.X64.gPowBlocks m'.dmem, b ∉ startBlocks m'.dmem res) ∧
    RandomStatics m'.dmem ∧ (KeysDrawn tb m.dmem → AgreeOn m.dmem m'.dmem hrkWrites) ∧ HoleKept m m'

/-- **`start`'s postcondition**: the runtime at some `σ'`, memory changed only in the slot, the output's `length` and
`fault_pc` (both `0`) and the statics `SM`; the program or the failure's status in the slot (`StartPost`), and what the call
leaves (`StartLeaves`). A program in the slot has passed `Bytecode::new`'s length check (`StartPost.len`). -/
def StartPostK [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop)
    (tb : BitVec 64) (σ : RtState) (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (at' outp 16) 16 p ∨ SM p) m m' ∧
    m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧ StartPost PR x outp res σ m σ' m'.dmem ∧
    StartLeaves S tb σ σ' res m m'

/-- **`start`'s contract**, for a set `SM` that holds the statics it writes: the return, or an allocation failure. The
entry's call takes it at `SM = InRegions (startWrites tb)`, the exact set. -/
def StartSpecK [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ x R buf cap, SpecOrAlloc (Kraken.label! startLabel) (StartPreK rt S SM tb σ x R buf cap)
    (StartPostK PR rt S SM tb σ x)

theorem StartPostK.post [Kraken.Labels] {PR : ProgramRepr} {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop}
    {tb : BitVec 64} {σ : RtState} {x : Input} {m m' : MachineData} (h : StartPostK PR rt S SM tb σ x m m') :
    StartPostM PR rt S SM σ x m m' :=
  let ⟨σ', h1, h2, h3, h4, _⟩ := h; ⟨σ', h1, h2, h3, h4⟩

end

end ProverX64V3Clmul.Shim.StartK
