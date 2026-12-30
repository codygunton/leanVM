module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.FormatFn
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Shim.Spec

/-!
# `Stream::pop`'s failing call: its contract (x86-64)

`Stream::pop` on a stream whose model pop fails formats a `Fault::Witness` message with `alloc::fmt::format`. Both walks
call it: `walk::<Mem>` in the program's own run, `walk::<Segment>` in a claim's.

- `PopFailPre`: what the failing paths read: the stream's 40 bytes, the entry at its cursor (`EntryVecAt`: the code compares that
  `Vec`'s length word, not the model's entry, with `len`), the stream's name (`StreamNameIn`), the three templates (`PopTemplatesAt`).
  `PopFailPre.entryLen`: the length word is the model entry's length;
- `PopFailPost`, `PopFailHolePost`: the return, a fault with tag `5` that owns its message, and the hole left alone;
- `PopShort`: the stream's name is short, if the run needs it; `StreamNameIn.few`: it is, where no long name is among the reads;
- `PopFailE`: the contract under a run `E`, whose bytes `PopIn` gives; `PopFailHoleOk`: in the program's own run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Stream Fault)

@[expose] public section

/-- `Stream::pop`. -/
def popLabel : Label :=
  "_RNvMs6_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_6Stream3pop"

/-- A `Stream`'s bytes. -/
abbrev streamBytes : Nat := 40

/-- **`Stream::pop(out, self, len)`'s failing call** (RDI, RSI, EDX), the stream `st` with entries'
slice `e` at RSI, on the reads `rd`: the runtime's precondition, the direction flag clear, RSP `8`
modulo `16`; the result's 72 bytes (`OutOk`); `len` in EDX; the stream's 40 bytes on `rd`, not wrapping; the
entry at the stream's cursor, if any, a `Vec<F192>` on `rd` (`EntryVecAt`: its length word, which
the code compares with `len`, the model entry's length); the stream's name on `rd`
(`StreamNameIn`); `Stream::pop`'s three templates (`PopTemplatesAt`); every byte of `rd` data
memory, none of the runtime's, off the call's stack and apart from the result. -/
def PopFailPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Stream)
    (e : BitVec 64 × Nat) (len : Nat) (rd : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    OutOk σ m S (reg m .rdi) faultBytes ∧ StreamAt m.dmem (reg m .rsi) e st ∧
    u32Arg m .rdx = len ∧ (∀ q < streamBytes, rd (reg m .rsi + BitVec.ofNat 64 q)) ∧
    (∀ ents, st.entries = some ents → ∀ hn : st.next < ents.size,
      EntryVecAt rd m.dmem (e.1 + BitVec.ofNat 64 (24 * st.next)) ents[st.next]) ∧
    StreamNameIn rd m.dmem (reg m .rsi) ∧ PopTemplatesAt σ m S ∧ NoWrap (reg m .rsi) streamBytes ∧
    ∀ p, rd p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      ¬ InRange (reg m .rdi) faultBytes p

/-- **The entry at the cursor has its model length in memory**: under `PopFailPre`, the length
word of the entry's `Vec` (at `16`, which `Stream::pop` compares with `len`) is the model entry's
length, so the code takes the failing path exactly when the model's pop fails. -/
theorem PopFailPre.entryLen [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {st : Stream}
    {e : BitVec 64 × Nat} {len : Nat} {rd : BitVec 64 → Prop} {m : MachineData}
    (h : PopFailPre rt S σ st e len rd m) {ents : Array (List LeanVM.Parameters.E)}
    (he : st.entries = some ents) (hn : st.next < ents.size) :
    WordAt m.dmem (e.1 + BitVec.ofNat 64 (24 * st.next) + 16#64) 8 ents[st.next].length := by
  obtain ⟨-, -, -, -, -, -, -, hE, -⟩ := h
  obtain ⟨_, hv, -⟩ := hE ents he hn
  exact hv.2.2.1

/-- **`Stream::pop`'s failing return**, the model's fault `f`: memory changed only in the result,
which the runtime does not take; the result the fault `Witness` (its tag `faultTag f` at `0`, its
message a new `String` at `8` owning the block `eb`, handed out and live); the direction flag
clear. -/
def PopFailPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Fault)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ' (InRange (reg m .rdi) faultBytes) m m' ∧
    NotOwned σ' [(reg m .rdi, faultBytes)] ∧ WordAt m'.dmem (reg m .rdi) 4 (faultTag f) ∧
    NewStringAt m'.dmem (reg m .rdi + 8#64) eb ∧ LiveSwap σ σ' [] eb ∧ HandedAll S σ σ' m m' eb

/-- `PopFailPost` with the hole left alone (`HoleKept`), which its `RtPost` does not give: that lets unmapped bytes change. -/
def PopFailHolePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Fault)
    (m m' : MachineData) : Prop :=
  PopFailPost rt S σ f m m' ∧ HoleKept m m'

/-- **The bytes of the run `E` that the failing call takes**, the runtime in `σ`: its stack, the result's 72 bytes, the reads `rd`, the
templates. -/
structure PopIn [Kraken.Labels] (E : RunCfg) (S : Nat) (σ : RtState) (rd : BitVec 64 → Prop) (m : MachineData) : Prop where
  stk : E.OnStk S m
  out : Owns E (InRange (reg m .rdi) faultBytes)
  rd : ∀ q, rd q → RdLive E σ q
  consts : Reads E (InRegions errConstRegions)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw E σ S m fun _ ↦ False

/-- **The stream's name is short**, if the run needs it: the stream at RSI. -/
def PopShort [Kraken.Labels] (E : RunCfg) (m : MachineData) : Prop := AnyStop E ∨ NameFew m.dmem (reg m .rsi)

/-- **The pop's failure under the run `E`**: called on a stream whose model pop fails with `f`, it returns that fault, or stops. -/
def PopFailE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (st : Stream) e len rd (f : Fault), st.pop len = .error f →
    E.SpecStop (Kraken.label! popLabel) (fun m ↦ (PopFailPre rt S σ st e len rd m ∧ PopIn E S σ rd m) ∧ PopShort E m) (PopFailHolePost rt S σ f)

/-- **The pop's failure in the program's own run.** -/
def PopFailHoleOk [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (st : Stream) e len rd (f : Fault), st.pop len = .error f →
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! popLabel) (PopFailPre rt S σ st e len rd) (PopFailHolePost rt S σ f)

end

public section

/-- **A stream's name is short** where no long one is among the reads. -/
theorem StreamNameIn.few {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} (h : StreamNameIn R d a) (hn : NoLong R) : NameFew d a := fun sl hw ↦ by
  obtain ⟨q, sl', -, h8, -, hnw, hrd⟩ := h
  obtain rfl : sl = sl' := hw.2.symm.trans h8.2
  exact hn _ _ hnw hrd

/-- **A stream's pop fails with a `Witness` fault.** -/
theorem faultTag_pop {s : Stream} {len : Nat} {f : Fault} (h : s.pop len = .error f) : faultTag f = 5 := by
  unfold Stream.pop at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- **The model's pop of stream `sid` failing** is the stream's pop failing. -/
theorem popStream_err {streams : Array Stream} {sid len : Nat} {f : Fault}
    (hi : sid < streams.size) (h : ProverAsm.Model.Execute.popStream streams sid len = .error f) :
    streams[sid].pop len = .error f := by
  unfold ProverAsm.Model.Execute.popStream at h
  rw [Array.getElem?_eq_getElem hi] at h
  simp only [bind, Except.bind] at h
  cases hp : streams[sid].pop len with
  | error e => rw [hp] at h; cases h; rfl
  | ok p => rw [hp] at h; cases h

end

end ProverX64V3Clmul.Execute.SegWalk
