import ProverAsm.Wave0.TlsPair
import ProverAsm.Wave0.Model
import ProverAsm.Wave0.Aligned

/-!
# P.03: the composition

`P03_of`: the frozen `P03` from four groups of premises, each with its own producer:

- `P02` for the image (P.02), and `LinkedRuntimeInstance` for the extension sections `X` of the process;
- `Observed`: what one real invocation shows, as fields of its snapshots;
- the runtime's `Contracts`, which the entry theorems take too;
- `ModelMem`: a model state that agrees with the captured one on the entry's registers, the tables and the loader's slots
  (not on the rest of the memory), and `EntryImg` at it.

The other conjuncts are proved here: the alignments, `TlsPairCorrespondence`, the binding targets' mappings,
`LoaderImage`, `ImageData` and `GotSlots`.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.ElfWitness
open ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement Wave0.Host

/-- **What the snapshots of one invocation must show.** -/
structure Observed [_root_.Host] (e : Entry) (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite)
    (run : LoadedRun) : Prop where
  page : run.image.base % 4096 = 0
  onceWord : CapturedData run.initial run.image.backing
    (BitVec.ofNat 64 (run.image.base + (addrOf ExecuteTableLabel).toNat + 656)) 8 true
  code : ∀ i, i < pinnedSpec.codeFns.length →
    FixedMapping run.initial run.image (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum true ∧
      FixedMapping run.returned run.image (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum true
  rodata : ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
    FixedMapping run.initial run.image v t.2.length false
  relro : ∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (run.image.base + v)) (t.2.map RelroItem.size).sum false ∧
      ∀ j (hj : j < t.2.length), CapturedRelroItem run.image.base v
        (run.image.base + v + ((t.2.take j).map RelroItem.size).sum) run.initial.state.data.dmem t.2[j]
  data : ∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.dataSecs.zip lay.dataAddrs →
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (run.image.base + v)) (t.2.map RelroItem.size).sum true
  libs : ∀ lib ∈ run.loader :: run.libraries, lib.LoadHeaders ∧
    (∃ seg ∈ lib.phdrs, seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_X ≠ 0 ∧ 0 < seg.pFilesz) ∧
    ∀ seg ∈ lib.phdrs, seg.pType = PT_LOAD → seg.pFlags &&& PF_X ≠ 0 →
      FixedMapping run.initial lib seg.pVaddr seg.pFilesz true
  bindings : ∀ b ∈ run.bindings, b.sym ∈ proverLoaderSyms ∧ b.provider ∈ run.loader :: run.libraries ∧
    ∃ seg ∈ b.provider.phdrs, seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_X ≠ 0 ∧ seg.pVaddr ≤ b.target ∧
      b.target < seg.pVaddr + seg.pFilesz
  slots : ∀ l ∈ proverLoaderSyms, ∃ s, x64LoaderSlot bs l = some s ∧
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (run.image.base + s)) 8 false ∧
    WordAt run.initial.state.data.dmem (BitVec.ofNat 64 (run.image.base + s)) 8 ((run.bound l).getD 0)
  tp : CapturedData run.initial run.image.backing run.fsBase 8 true
  tpSelf : WordAt run.initial.state.data.dmem run.fsBase 8 run.fsBase.toNat
  cells : ∀ c ∈ tlsCellOffs, CapturedData run.initial run.image.backing (run.fsBase + c.1) c.2 true
  callMap : FixedMapping run.atCall run.image (calls e).pc 5 true
  callPc : run.atCall.state.pc = Int64.ofNat (run.image.base + (calls e).pc)
  startPc : run.initial.state.pc =
    Int64.ofBitVec ((Kraken.label! e.label).toBitVec + BitVec.ofNat 64 run.image.base)
  startRsp : rspOf run.initial.state.data + 8#64 = rspOf run.atCall.state.data
  startRdi : reg run.initial.state.data .rdi = reg run.atCall.state.data .rdi
  startRsi : reg run.initial.state.data .rsi = reg run.atCall.state.data .rsi
  finishPc : run.returned.state.pc = retOf run.initial.state.data
  finishSite : run.returned.state.pc = Int64.ofNat (run.image.base + (calls e).pc + 5)
  finishMap : FixedMapping run.returned run.image ((calls e).pc + 5) 1 true
  finishRsp : rspOf run.returned.state.data = rspOf run.initial.state.data + 8#64
  status : ProverAsm.Statement.status run.returned.state.data = 0

/-- **What ties the model state `m` to the captured entry state under the load bias**: the registers that the entry
reads, the direction flag, and of the memory only the read-only tables, the relocated tables' words and the loader's
slots. Nothing here ties the stack, the heap, the input, the statics or the thread-locals of `m` to the captured memory.
The words of `tls_index` and of `__tls_get_addr`'s slot are the model's own: no process has them. -/
structure ModelMem [_root_.Host] (bs : ByteArray) (lay : X64ElfLayout) (site : Nat) (run : LoadedRun) (σ : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = BitVec.ofNat 64 (modelAddr run.image.base (rspOf run.initial.state.data).toNat)
  ret : retOf m = Int64.ofNat (site + 5)
  rdi : reg m .rdi = BitVec.ofNat 64 (modelAddr run.image.base (reg run.initial.state.data .rdi).toNat)
  rsi : reg m .rsi = BitVec.ofNat 64 (modelAddr run.image.base (reg run.initial.state.data .rsi).toNat)
  df : m.df = run.initial.state.data.df
  rodata : ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs → ∀ i < t.2.length,
    m.dmem.get? (BitVec.ofNat 64 (v + i)) = run.initial.byteAt (run.image.base + v + i)
  syms : ∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
    ∀ j (hj : j < t.2.length) l, t.2[j] = .sym l →
      WordAt m.dmem (BitVec.ofNat 64 (v + ((t.2.take j).map RelroItem.size).sum)) 8 (Kraken.label! l).toBitVec.toNat
  relro : ∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
    ∀ j (hj : j < t.2.length), (∀ l, t.2[j] ≠ .sym l) → ∀ i < t.2[j].size,
      m.dmem.get? (BitVec.ofNat 64 (v + ((t.2.take j).map RelroItem.size).sum) + BitVec.ofNat 64 i) =
        run.initial.state.data.dmem.get?
          (BitVec.ofNat 64 (run.image.base + v + ((t.2.take j).map RelroItem.size).sum) + BitVec.ofNat 64 i)
  slots : ∀ l ∈ proverLoaderSyms, ∀ s, x64LoaderSlot bs l = some s →
    WordAt m.dmem (BitVec.ofNat 64 s) 8 (boundWord run.image.base (run.bound l))
  tls : LoaderTls m
  tlsSlot : WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat
  tlsSlotWrap : NoWrap (gotAddr "__tls_get_addr") 8
  tlsSlotOff : ∀ l ∈ proverGotSyms, Apart (gotAddr l) 8 (gotAddr "__tls_get_addr") 8
  own : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)
  live : ∀ b ∈ σ.live, GotApart b.1 b.2

/-- **`P03` from its producers.** -/
theorem P03_of {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h2 : P02 bs lay calls X hX)
    (himg : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      run.image.bytes.data = bs.data ∧ run.image.header = elf.ehdr ∧ run.image.phdrs = elf.phdrs)
    (hi : LinkedRuntimeInstance bs lay X hX run.image.base run.bound) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    run.image.base + (addrOf ExecuteTableLabel).toNat + 664 ≤ 2 ^ 64 →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap := by
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro o hwrap hC hm hE
  have hok : verifyX64Elf pinnedSpec bs lay = .ok () := h2.2.2.1
  have hpv := executePlaceValueAligned_zero hok hX
  have htab : ExecuteTableAligned 0 := by
    obtain ⟨-, -, -, -, -, elf, -, -, -, -, -, -, -, -, h, -⟩ := h2
    exact h
  have hpage := o.page
  have hLI := loaderImage_of_words hi hm.slots
  have hrl := (layout_lengths hX).1
  refine ⟨h2, himg, hi, hpv, executePlaceValueAligned_bias (by omega) hpv, htab,
    executeTableAligned_bias (by omega) hwrap htab, o.onceWord, o.code, o.rodata, o.relro, o.data, o.libs,
    fun b hb => ?_, o.slots, o.tp, o.tpSelf, o.cells, tlsPairCorrespondence_of_contracts h2 hi hC, o.callMap, o.callPc,
    o.startPc, o.startRsp, o.startRdi, o.startRsi, o.finishPc, o.finishSite, o.finishMap, o.finishRsp, o.status, m, hLI,
    hm.rsp, hm.ret, hm.rdi, hm.rsi, hm.df, ⟨?_, fun t ht => ?_⟩, hm.tls, ?_, ?_, hE⟩
  · obtain ⟨h1, h2, h3⟩ := o.bindings b hb
    exact ⟨h1, h2, binding_of_segment (o.libs _ h2).2.2 h3⟩
  · exact rodata_model hok hX (rodata_loaded hok himg o.rodata) hm.rodata
  · have hmem : t ∈ proverX64ElfSpec.relroSecs := by
      rw [spec_relroSecs]
      exact List.mem_append_left _ ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hz := mem_zip_getD hj hrl
    exact relro_model (structuralOkExt_relro hX j hj) (o.relro _ _ hz).2 (hm.syms _ _ hz) (hm.relro _ _ hz)
  · exact gotSlots_of_loader hi hLI hm.tlsSlot hm.tlsSlotWrap hm.tlsSlotOff hm.own hm.live
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hplt, -⟩ := hC
    exact hplt

end Wave0.LoadBind
