module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.ExecRestOf
import ProverAsm.Heavy
-- the body of `InMem`
import all ProverAsm.Contract.Prove.FirstCall

/-!
# `leanvm_prover_prove` at the first call of a process (x86-64)

`prove_published` is for each call: its premises on the entry's state are `LegalCall`, `ExecOnlyAt`, and that the memory `M` of an earlier call is off the executor's
read-only objects. At the first call no earlier call has kept memory, and all three follow from the loaded image, the process's start and the caller's part.

- `entryImage`: one image for the two that the premises name. So the executor's objects have no premise of their own (`execOnlyAt_first`);
- `EntryImage.legalCall_first`: the first call is legal;
- **`prove_published_first`**: `prove_published` with `LoadedImage entryImage`, `ProcessStart` and `ProveInput` in the place of the three premises.

**The memory `M` of a first call** is not empty: `ReadyState` puts the dispatcher's own thread-locals (`OwnThread`) in it, and `legalCall_not_empty` shows that no legal call
has an empty one. It is these thread-locals and no other byte, off the executor's objects (`ObjectsAt.first_off`).

**Consistency**: `ProverAsm/Witness/FirstCall.lean` has a state with the three premises. It says nothing of a real process.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

@[expose] public section

/-- **What a call of Prove reads**: the image of the proving stages and the objects that only the executor names. -/
def entryImage : Image := proveImageAll.add execOnly

end

public section

/-! ## One image for both -/

/-- The objects of the second image. -/
private theorem sub_add_right (I J : Image) : J.Sub (I.add J) where
  tables _ h := List.mem_append_right _ h
  parts _ h := List.mem_append_right _ h
  reads _ h := List.mem_append_right _ h
  aligns _ h := List.mem_append_right _ h
  slots _ h := List.mem_append_right _ h
  jumps _ h := List.mem_append_right _ h
  got _ h := List.mem_append_right _ h
  weak _ h := List.mem_append_right _ h
  tls _ h := List.mem_append_right _ h
  statics _ h := List.mem_append_right _ h
  onces _ h := List.mem_append_right _ h
  locals _ h := List.mem_append_right _ h
  groups _ h := List.mem_append_right _ h

theorem proveAll_sub_entry : proveImageAll.Sub entryImage := Image.sub_add_left _ _

theorem execOnly_sub_entry : execOnly.Sub entryImage := sub_add_right _ _

section
variable [Kraken.Labels] {I J K : Image} {R R' : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}

/-- **An image that lists the objects of `I` and of `J` has those of `J` beside `I`.** -/
theorem ObjectsAt.of_callImage (h : CallImage K σ tb off n unit R buf cap m) (hI : I.Sub K) (hJ : J.Sub K) : ObjectsAt I J σ tb n unit R buf cap m where
  file := h.file.of_sub hJ
  align a ha := h.link.align a (hJ.aligns ha)
  noWrap r hr := h.link.noWrap r (List.mem_append_left _ (List.mem_append_left _ (hJ.readOnly hr)))
  got r hr := h.link.got r (List.mem_append_left _ (List.mem_append_left _ (hJ.readOnly hr)))
  held r hr := h.held.held r (List.mem_append_left _ (List.mem_append_left _ (hJ.readOnly hr)))
  off r hr w hw q hq := (List.mem_append.1 hw).elim (fun hw ↦ h.link.off r (List.mem_append_left _ (hJ.readOnly hr)) w (hI.writable hw) q hq)
    fun hw ↦ h.held.cellsOff r (List.mem_append_left _ (List.mem_append_left _ (hJ.readOnly hr))) w (hI.cells tb hw) q hq
  gotOff r hr l hl := h.link.gotOff r (List.mem_append_left _ (hJ.readOnly hr)) l (append_sub hI.got hI.weak hl)
  tlsOff l hl r hr := h.link.tlsOff l (hI.tls hl) r (hJ.readOnly hr)

/-- The objects of `J` for a smaller area of the input. -/
theorem ObjectsAt.areas (h : ObjectsAt I J σ tb n unit R buf cap m) (hR : ∀ p, R' p → R p) : ObjectsAt I J σ tb n unit R' buf cap m where
  file := h.file
  align := h.align
  noWrap := h.noWrap
  got := h.got
  held r hr := ⟨(h.held r hr).1, fun q hq ↦
    let ⟨h1, h2, h3⟩ := (h.held r hr).2 q hq
    ⟨h1, h2, fun hc ↦ h3 (hc.imp_left (hR q))⟩⟩
  off := h.off
  gotOff := h.gotOff
  tlsOff := h.tlsOff

end

/-! ## The premises of a legal call -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat}
  {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **No legal call has an empty memory `M`**: the dispatcher's `WORKER_ID` is in it. -/
theorem legalCall_not_empty : ¬ LegalCall b x R tb cell off (fun _ ↦ False) t := fun h ↦
  h.ready.thread cell (.inr (.inl (by simp [InRange])))

/-- **The executor's objects at the entry of a first call.** -/
theorem execOnlyAt_first (h : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) :
    ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 :=
  (ObjectsAt.of_callImage h.callImage (prove_sub_all.trans proveAll_sub_entry) execOnly_sub_entry).areas fun _ hp ↦ hp.1

/-! ## The run -/

variable {Sw S Sc cd : Nat} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` at the first call of a process**, from its entry to `prove_execution`'s entry and the cuts of its build, for the published run, or to one of the
other ends of `PublishedEnd`. -/
theorem prove_published_first
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file. `hg`: the vtable of `TABLES`' `Once`.
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The first state of the process: the loaded image and the statics' first values. The input, the stack and the heap.
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S
      (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_published hl hm hp hcd L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hf hρ hstart hex Rp hparts

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.legalCall_not_empty
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execOnlyAt_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_first
