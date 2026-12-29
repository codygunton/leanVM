module

public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Shim.ProgramNew.Contract

/-!
# `start`'s contract with the statics it writes

`start` writes statics besides its slot and the output's words, on each call or on the first:

- `RandomState::new` takes the thread's hash keys from `KEYS` and counts the first one up; the first use on a thread
  draws both keys and sets the state byte (24 bytes of thread-local storage);
- that draw, `hashmap_random_keys`, may write `DEVICE`, `GETRANDOM_AVAILABLE`, `GRND_INSECURE_AVAILABLE` and
  `OS_FUNCTIONS` (`hrkWrites`);
- `Program::new`'s `g_pow` builds `TABLES` (56 bytes and two heap buffers) if no call has.

`startWrites` lists them. `StartPreK` is `StartPre` with what these three need, `StartPostK` the return with the
statics in the frame and what is left of the live blocks, of `TABLES` (`TablesLeft`), of the random statics and of the
hole, on a success and on a failure. A contract whose frame has no static (`StartSpec` at `fun _ ↦ False`) is false of the
code.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion)

@[expose] public section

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

/-- **`start`'s precondition with the statics it writes.** -/
def StartPreK [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (x : Input)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop :=
  StartPre rt S SM σ x R buf cap m ∧ StaticsPre SM tb σ m S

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
the runtime's or not data memory at the call); `TABLES` (`TablesLeft`), after a success (word `0` of the slot
`res` is not the niche) built, and its two buffers, which outlive the call, none of the blocks the caller drops
(`startBlocks`); the random statics valid, and unchanged where the
thread had its keys at the call (`KeysDrawn`); the hole left alone. -/
def StartLeaves [Kraken.Labels] (S : Nat) (tb : BitVec 64) (σ σ' : RtState) (res : BitVec 64) (m m' : MachineData) : Prop :=
  KeepsLive σ σ' ∧
    (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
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

end ProverX64V3Clmul.Shim.Start
