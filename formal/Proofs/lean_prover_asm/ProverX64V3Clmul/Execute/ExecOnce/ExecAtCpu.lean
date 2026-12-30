module

public import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
public import ProverAsm.Contract.Prove.HoldStarted
public import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# `ExecLoaded` at `cpu::prove`'s call (x86-64)

`execute_once` reads the objects of `execOnly`. `ExecOnlyAt` says at Prove's entry that they are loaded there. The run to `cpu::prove`'s call keeps them (`prove_to_cpu_prove_kept`).

- `ObjectsAt.extra`: the objects are bytes that the run keeps (`ExtraAt`), from the entry's relation only;
- `ObjectsAt.at_cpu`: they are so at the call;
- **`ExecLoaded.at_call_of`**: `ExecLoaded` at the call, for the memory that `cpu::prove` can write.

`hMx` is of the entry: the memory `M` that an earlier call keeps has no byte of these objects.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)
open ProverX64V3Clmul.Shim.StartK (startWrites)

public section

section
variable [Host] {M R : BitVec 64 → Prop} {σ σ' : RtState} {tb cell buf : BitVec 64} {off n unit cap S : Nat} {m m' : MachineData} {t : Option GPowHdr}

/-- The statics and thread-locals of `proveImageAll` are off the objects of `execOnly`. -/
theorem ObjectsAt.off_all (h : ExecOnlyAt σ tb n unit R buf cap m) {q : BitVec 64} (hq : InRegions execOnly.readOnly q) :
    ¬ InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := by
  obtain ⟨r, hr, hx⟩ := hq
  rintro ⟨w, hw, hx'⟩
  refine h.off r hr w ?_ q hx hx'
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact List.mem_append_left _ (List.mem_map.2 ⟨l, proveAll_sameRest.statics l hl, rfl⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact List.mem_append_right _ (List.mem_map.2 ⟨l, proveAll_sameRest.locals l hl, rfl⟩)

/-- **The objects of `execOnly` are bytes that the run to `cpu::prove`'s call keeps.** -/
theorem ObjectsAt.extra (h : ExecOnlyAt σ tb n unit R buf cap m) : ExtraAt (InRegions execOnly.readOnly) tb σ n unit R buf cap m where
  mapped := fun _ ⟨r, hr, hx⟩ ↦ BarFix.mapped (h.held r hr).1 hx
  off := fun q ⟨r, hr, hx⟩ ↦ (h.held r hr).2 q hx
  got := fun l hl i hi ⟨r, hr, hx⟩ ↦ h.got r hr l hl i hi hx
  start := fun _ hq hw ↦ ObjectsAt.off_all h hq (stat_image (written_stat hw))

/-- **They are loaded at the call too.** -/
theorem ObjectsAt.at_cpu (h : ExecOnlyAt σ tb n unit R buf cap m) (k : ExtraKept (InRegions execOnly.readOnly) m.dmem S σ' m') :
    ExecOnlyAt σ' tb S 0 (fun _ ↦ False) 0 0 m' where
  file := h.file.of_same fun r hr q hx ↦ by
    refine k.same q ⟨r, ?_, hx⟩
    simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using hr
  align := h.align
  noWrap := h.noWrap
  got := h.got
  held := fun r hr ↦ ⟨fun i hi ↦ k.mapped _ ⟨r, hr, inRange_offset hi⟩, fun q hx ↦ k.off q ⟨r, hr, hx⟩⟩
  off := h.off
  gotOff := h.gotOff
  tlsOff := h.tlsOff

/-- **The executor's image is loaded at `cpu::prove`'s call**, off all that the call can write. `h`, `ht`, `hMx`: facts of Prove's entry `m`; `k`, `hs`: what
`prove_to_cpu_prove_kept` gives at the call `m'`. -/
theorem ExecLoaded.at_call_of {PR : ProverAsm.Model.End.ProgramRepr} {program : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {σs : RtState} {ms : MachineData}
    (h : ExecOnlyAt σ tb n unit R buf cap m) (ht : DlogTableAt σ m.dmem t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (k : ExtraKept (InRegions execOnly.readOnly) m.dmem S σ' m') (hs : SharedCall PR tb cell off σs ms (sharedMem tb (withTables M m'.dmem) t) S σ' program bl m')
    (hl : ExecLink) (hp : ExtraPlaced) :
    ExecLoaded (fun q ↦ callMine S m' q ∨ HeldMem σ' (sharedMem tb (withTables M m'.dmem) t) q) σ' m' tb off := by
  refine .of_callImage ((hs.image.of_sub prove_sub_all).exec (ObjectsAt.at_cpu h k)) (fun q hq hz ↦ ?_) hs.hole hl hp
  obtain ⟨r, hr, hx⟩ := hq
  have hr' : r ∈ proveImage.fixed ∨ r ∈ execOnly.readOnly := by
    simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append,
      execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.append_nil] at hr ⊢
    tauto
  rcases hr' with hr | hr
  · exact hs.off q hz ⟨r, prove_sub_all.fixed hr, hx⟩
  have hX : InRegions execOnly.readOnly q := ⟨r, hr, hx⟩
  obtain ⟨-, hlive, -⟩ := k.off q hX
  rcases hz with (hz | ⟨o, ho, hz⟩) | hz
  · exact (k.off q hX).2.2 (.inr (.inr (.inr hz)))
  · exact k.objs.range ho q hX hz
  rcases hz with (((hz | hz) | hz) | hz) | ⟨b, hb, -, hz⟩
  · exact hMx q hz hX
  · obtain ⟨b, hb, hz⟩ := hz
    obtain ⟨M', t', hv, -⟩ := vocab_iff.1 hs.shared.1
    exact hlive b (gPow_live hv.ready.tables hb) hz
  · exact ObjectsAt.off_all h hX (stat_image hz)
  · rcases table_facts (tb := tb) ht hz with hz | ⟨b, hb, hz⟩
    · exact ObjectsAt.off_all h hX hz
    · exact ((h.held r hr).2 q hx).2.1 b hb hz
  · exact hlive b hb hz

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ObjectsAt.extra
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ObjectsAt.at_cpu
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.at_call_of
