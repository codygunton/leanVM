module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Runtime.LibcWitness.HoleLib
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# The entry of `prove_execution` for a library that owns bytes that no process maps

`AtProveExecution.addOwn`: **if the records of `prove_execution`'s entry (`AtProveExecution`) hold for the runtime `rt`, and no byte of `U` is data memory at the two calls, they hold for the runtime `rt.unmapped U`**, its states
with the bytes `U` besides. So each example of the entry on the witness's library is one on the library that owns the hole. The lemmas before it do the same for each record: nothing of the call is in `U`, since all of it is
data memory.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverX64V3Clmul.Shim (CpuProvePreGot CallerObjs)
open ProverAsm.Contract.Layout

public section

section
variable {U : BitVec 64 → Prop} {σ σ' : RtState} {d : DataMem} {m m' : MachineData} {q a : BitVec 64} {n S : Nat}

theorem mapped_in (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have h := h (q - a).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

theorem HeapByte.addOwn {Z : BitVec 64 → Prop} (h : HeapByte Z σ m q) : HeapByte Z (σ.addOwn U) m q := h.imp_left .inl

theorem RunSeg.addOwn {Z : BitVec 64 → Prop} (h : RunSeg Z σ m σ' m') : RunSeg Z (σ.addOwn U) m (σ'.addOwn U) m' where
  own q hq := hq.elim (fun hq ↦ (h.own q hq).imp_left .inl) fun hq ↦ .inl (.inr hq)
  live b hb q hq := (h.live b hb q hq).imp_left .inl
  gone q hq := (h.gone q hq).imp_left .inl
  same q hq := h.same q fun hx ↦ hq (HeapByte.addOwn hx)
  hole := h.hole

theorem SegCall.addOwn {Z : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} (h : SegCall Z σ m S L σ' m') : SegCall Z (σ.addOwn U) m S L (σ'.addOwn U) m' :=
  ⟨RunSeg.addOwn h.1, fun q hq ↦ (h.2 q hq).addOwn⟩

theorem HeldIn.addOwn {Z H : BitVec 64 → Prop} (h : HeldIn Z σ m σ' H) : HeldIn Z (σ.addOwn U) m (σ'.addOwn U) H := fun q hq ↦ (h q hq).addOwn

variable [Kraken.Labels] {tb cell pool wp buf : BitVec 64} {off unit cap T : Nat} {sc : Scratches} {H : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)}

theorem SegReads.addOwn {Z : BitVec 64 → Prop} (h : SegReads Z σ m L) : SegReads Z (σ.addOwn U) m L := fun q hq ↦ (h q hq).imp_left fun h ↦ h.addOwn

theorem CallerObjs.addOwn (h : CallerObjs σ m S L) (hU : NoneOf U m.dmem) : CallerObjs (σ.addOwn U) m S L := fun q hq ↦
  have ⟨a, b, c⟩ := h q hq
  ⟨a, b, fun i hi ↦ ⟨fun ho ↦ ho.elim (c i hi).1 (hU.absurd (a i hi)), (c i hi).2⟩⟩

theorem CallImage.addOwn {I : Image} {R : BitVec 64 → Prop} (h : CallImage I σ tb off n unit R buf cap m) (hU : NoneOf U m.dmem) : CallImage I (σ.addOwn U) tb off n unit R buf cap m where
  link := h.link
  file := h.file
  loader := h.loader
  held := { h.held with
    held := fun r hr ↦ ⟨(h.held.held r hr).1, fun q hq ↦ ⟨fun ho ↦ ho.elim ((h.held.held r hr).2 q hq).1 (hU.absurd (mapped_in (h.held.held r hr).1 hq)), ((h.held.held r hr).2 q hq).2⟩⟩
    cells := fun r hr ↦ ⟨(h.held.cells r hr).1, fun q hq ↦ ⟨fun ho ↦ ho.elim ((h.held.cells r hr).2 q hq).1 (hU.absurd (mapped_in (h.held.cells r hr).1 hq)), ((h.held.cells r hr).2 q hq).2⟩⟩ }

theorem TlsScratch.addOwn {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} (h : TlsScratch σ T tbs off lines d) (hU : NoneOf U d) : TlsScratch (σ.addOwn U) T tbs off lines d := fun i hi ↦
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h i hi
  ⟨h1, h2, h3, fun p hp ↦ ⟨fun ho ↦ ho.elim (h4 p hp).1 (hU.absurd (mapped_in h1.2.2.2.2.2.2.2.2.1 hp)), (h4 p hp).2⟩, h5, fun p hp ↦ ⟨(h6 p hp).1, fun ho ↦ ho.elim (h6 p hp).2.1 (hU.absurd (h6 p hp).1), (h6 p hp).2.2⟩, h7⟩

/-- **The pool is ready** in the state with the bytes `U`. -/
theorem PoolReady.addOwn (h : PoolReady σ T pool wp cell sc d) (hla : LiveApart σ d) (hU : NoneOf U d) : PoolReady (σ.addOwn U) T pool wp cell sc d :=
  ProverAsm.Runtime.PoolReady.of_agree h ⟨rfl, rfl⟩ (LiveApart.addOwn hla hU) (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl) (fun _ h ↦ h) (fun _ h ↦ h) (fun q ho ↦ ho.imp_right fun hu ↦ by rw [hU q hu]; rfl) fun _ _ ↦ rfl

/-- The pool where the build starts, set up or not. -/
theorem PoolAtStart.addOwn {cold : Option Nat} (h : PoolAtStart cold σ T pool wp cell sc d) (hla : LiveApart σ d) (hU : NoneOf U d) : PoolAtStart cold (σ.addOwn U) T pool wp cell sc d :=
  match cold, h with
  | none, h => PoolReady.addOwn h hla hU
  | some _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, TlsScratch.addOwn h4 hU, h5⟩

theorem SharedAt.addOwn {V : ExecVocab} (h : SharedAt V S σ H L m) (hla : LiveApart σ m.dmem) (hU : NoneOf U m.dmem) : SharedAt V S (σ.addOwn U) H L m :=
  ⟨V.Sh.step h.1 ⟨rfl, rfl⟩ (LiveApart.addOwn hla hU) (fun _ _ ↦ rfl) (fun p hp ho ↦ ho.elim (V.Sh.off h.1 p hp).2.1 (hU.absurd (V.Sh.off h.1 p hp).1)) (fun _ h _ ↦ h) fun _ h ↦ .inl h, h.2⟩

/-- The first state of the process may have the bytes `U` too. -/
theorem SharedAt.addOwn_start {σs : RtState} {ms : MachineData} (h : SharedAt (readyVocab tb cell off σs ms) S σ H L m) : SharedAt (readyVocab tb cell off (σs.addOwn U) ms) S σ H L m := h

theorem SharedAt.addOwn_startWhole {σs : RtState} {ms : MachineData} (h : SharedAt (readyVocab tb cell off σs ms).whole S σ H L m) : SharedAt (readyVocab tb cell off (σs.addOwn U) ms).whole S σ H L m := h

theorem SharedCall.addOwn {PR : ProgramRepr} {σs : RtState} {ms : MachineData} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : SharedCall PR tb cell off σs ms H S σ program bl m) (hla : LiveApart σ m.dmem)
    (hU : NoneOf U m.dmem) : SharedCall PR tb cell off (σs.addOwn U) ms H S (σ.addOwn U) program bl m where
  shared := (h.shared.addOwn hla hU).addOwn_start
  inputs := h.inputs
  hole := h.hole
  image := CallImage.addOwn h.image hU
  off := h.off
  live := h.live

theorem CpuProvePreGot.addOwn {PR : ProgramRepr} {rt : Runtime} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (h : CpuProvePreGot PR rt S σ x program bl ρ m)
    (hU : NoneOf U m.dmem) : CpuProvePreGot PR (rt.unmapped U) S (σ.addOwn U) x program bl ρ m :=
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  ⟨rtPre_unmapped h1 hU, h2, h3, h4, h5, h6, h7, h8, h9, h10, CallerObjs.addOwn h11 hU, h12⟩

end

theorem SharedEntry.addOwn [CallShape] [Host] {U : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {S off : Nat} {tb cell : BitVec 64} {H : BitVec 64 → Prop} {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {σs σ0 : RtState} {ms m0 : MachineData} {Z : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ρ : Nat} (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ m)
    (hU : NoneOf U m.dmem) : SharedEntry XR (rt.unmapped U) tb cell off (σs.addOwn U) ms Z (σ0.addOwn U) m0 S (σ.addOwn U) H x program bl e ks ebl kbl ρ m :=
  have ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩, h14, h15, h16, h17, h18⟩ := h
  ⟨⟨⟨rtPre_unmapped h1 hU, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, CallerObjs.addOwn h12 hU⟩, h13⟩, (SharedAt.addOwn h14 h1.2.2.1 hU).addOwn_startWhole, h15, SegCall.addOwn h16, SegReads.addOwn h17, HeldIn.addOwn h18⟩

/-- **What a process with no pool has at the entry**, for the library that owns `U`. `hR`: the runtime's state there, for that library. -/
theorem PoolGiven.addOwn [Kraken.Labels] {U : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {S off : Nat} {tb : BitVec 64} {sc : Scratches} {rt rt' : Runtime} {bl : List HeapBlock} {cold : Option Nat} (h : PoolGiven rt σ tb off bl m sc cold) (hR : RtPre rt' S (σ.addOwn U) m) (hU : NoneOf U m.dmem) :
    PoolGiven rt' (σ.addOwn U) tb off bl m sc cold :=
  match cold, h with
  | none, _ => trivial
  | some _, ⟨h1, line, h2, h3, h4⟩ => ⟨h1, line, h2, { h3 with
      run := ⟨hR.2.1, hR.2.2.1, hR.2.2.2.2.1⟩
      scratch := TlsScratch.addOwn h3.scratch hU
      image := fun r hr ↦ ⟨(h3.image r hr).1, fun q hq ↦ ⟨fun ho ↦ ho.elim ((h3.image r hr).2 q hq).1 (hU.absurd (mapped_in (h3.image r hr).1 hq)), ((h3.image r hr).2 q hq).2⟩⟩ }, h4⟩

/-- The call `b` at the runtime that owns `U`. -/
@[expose] def _root_.ProverX64V3Clmul.Shim.Ctx.addOwn (b : ProverX64V3Clmul.Shim.Ctx) (U : BitVec 64 → Prop) : ProverX64V3Clmul.Shim.Ctx := { b with rt := b.rt.unmapped U, σ₀ := b.σ₀.addOwn U }

/-- **`prove_execution`'s entry in the call, for the library that owns `U`**. -/
theorem AtProveExecution.addOwn [CallShape] [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop}
    {x : ProverAsm.Statement.Input} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ1 : RtState} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ebl kbl : List HeapBlock}
    {mx : MachineData} {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (h : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc) {U : BitVec 64 → Prop} (hU : NoneOf U m.dmem)
    (hX : NoneOf U mx.dmem) : AtProveExecution C (b.addOwn U) tb cell off Hm x (σ.addOwn U) program bl m (σ1.addOwn U) e ks ebl kbl mx cold T pool wp sc where
  prove := ⟨h.prove.made, CpuProvePreGot.addOwn h.prove.pre hU, SharedCall.addOwn h.prove.shared h.prove.pre.1.2.2.1 hU, { h.prove.places with }⟩
  ran := h.ran
  entry := h.entry.imp fun _ h ↦ SharedEntry.addOwn h hX
  call := h.call
  tables := h.tables
  sizes := h.sizes
  pool := { h.pool with
    image := CallImage.addOwn h.pool.image hX
    poolReady := have ⟨_, h1⟩ := h.entry; PoolAtStart.addOwn h.pool.poolReady h1.1.1.1.2.2.1 hX }
  given := have ⟨_, h1⟩ := h.entry; PoolGiven.addOwn h.given (SharedEntry.addOwn h1 hX).1.1.1 hX

end

#guard_axioms AtProveExecution.addOwn

end ProverAsm.Contract.Prove.EntryImage
