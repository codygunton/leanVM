module

public import ProverX64V3Clmul.Shim.StartK.PathMask
public import ProverAsm.Contract.Prove.HoldStarted
public import Bridge.ProverAsm.StatementX64.Rodata
import ProverAsm.Heavy

/-!
# The path's constant from the C entry to `start`'s call

The image lists have the object `.LCPI1124_0` as read-only data without its value (`setupImage.reads`). So the relation at the C
entry (`CallImage proveImageAll`) gives its place, and `pathMaskImage` names what it lacks, the value.

- `pathMask_pinned`: the value is the one in the statement's tables of the pinned assembly;
- `pathMaskImage_of_rodata`: loaded tables of the statement give the premise;
- `pathMask_place`: at the C entry the bytes are data memory, off the runtime, the live blocks and the call's objects;
- **`pathMask_start`**: the value at `start`'s call; **`startPreK_pathMask`**: `start`'s precondition there together with it.

**Open.** `FileAt pathMaskImage` at the memory of the C entry. It is a fact of the linked file and of its loading.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowBlocks)

@[expose] public section

/-- **What the C entry's relation lacks for the path's constant**: its bytes. The object itself is in `setupImage.reads`. -/
def pathMaskImage : Image where
  parts := [(".LCPI1124_0", 0, pathMask)]

end

public section

/-- **The value is the pinned assembly's.** -/
theorem pathMask_pinned : (".LCPI1124_0", pathMask) ∈ ProverAsm.Statement.X64.proverRodata := by
  have h0 : (".LCPI1124_0", pathMask) ∈ ProverAsm.Statement.X64.proverConstants0 := by decide +kernel
  have h1 : (".LCPI1124_0", pathMask) ∈ ProverAsm.Statement.X64.proverConstants :=
    List.mem_flatten.mpr ⟨_, List.mem_cons_self, h0⟩
  unfold ProverAsm.Statement.X64.proverRodata
  rw [List.mem_eraseDups]
  exact List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.proverConstants, by simp only [List.mem_cons, true_or, or_true], h1⟩

/-- The premise is `PathMaskAt`, in the form of the image relation. -/
theorem pathMaskImage_iff [Kraken.Labels] {d : DataMem} : FileAt pathMaskImage d ↔ PathMaskAt d := by
  refine ⟨fun h ↦ part_zero h List.mem_cons_self, fun h ↦ ⟨fun _ ht ↦ (List.not_mem_nil ht).elim, fun p hp ↦ ?_,
    fun _ hs ↦ (List.not_mem_nil hs).elim, fun _ hj ↦ (List.not_mem_nil hj).elim⟩⟩
  obtain rfl := List.mem_singleton.mp hp
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

/-- **The premise from loaded read-only tables**, each of the statement's at its label. -/
theorem pathMaskImage_of_rodata [Kraken.Labels] {d : DataMem}
    (h : ∀ t ∈ ProverAsm.Statement.X64.proverRodata, BytesAt d (addrOf t.1) t.2) : FileAt pathMaskImage d :=
  pathMaskImage_iff.mpr (h _ pathMask_pinned)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {m : MachineData}

/-- **The constant's place at the C entry**, from the image relation as it is: data memory, off the runtime, the live blocks
and the call's objects. -/
theorem pathMask_place (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) :
    Mapped b.m0.dmem (addrOf ".LCPI1124_0") 16 ∧
      ∀ q, InRange (addrOf ".LCPI1124_0") 16 q → OffRun b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0 q :=
  have h : (".LCPI1124_0", 16) ∈ setupImage.reads := by decide +kernel
  himg.held.held _ (List.mem_append_left _ (reads_fixed (setup_sub_all.reads h)))

/-- **The value at `start`'s call in Prove**, from the C entry: the walk before the call writes the entry's own stack only. -/
theorem pathMask_start (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : FileAt pathMaskImage b.m0.dmem) (hat : AtStart b m) : PathMaskAt m.dmem :=
  bytesAt_congr (pathMaskImage_iff.mp hmask) fun _ hi ↦ hat.same _ fun hx ↦
    ((pathMask_place himg).2 _ (inRange_offset hi)).2.2 (.inr (.inr (.inr (stack_call.mp hx))))

/-- **`start`'s precondition at its call, together with the value**: `startPreK_entry`, whose premises these are but
`hmask`. -/
theorem startPreK_pathMask (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : FileAt pathMaskImage b.m0.dmem) (hpath : addrOf hrkPathError ≠ 0) (hh : HoleUnmapped b.m0.dmem)
    (he : EntryBase b x R) (hrnd : RandomStatics b.m0.dmem)
    (hlive : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q) (hat : AtStart b m)
    (hpre : StartPre b.rt b.S (fun _ ↦ False) b.σ₀ x R b.buf b.cap m) :
    StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m ∧ PathMaskAt m.dmem :=
  ⟨startPreK_entry himg hpath hh he hrnd hlive hout hat.rsp hat.rdi hat.rdx hat.same hpre, pathMask_start himg hmask hat⟩

end

end

#guard_axioms pathMask_pinned
#guard_axioms pathMaskImage_of_rodata
#guard_axioms pathMask_place
#guard_axioms pathMask_start
#guard_axioms startPreK_pathMask

end ProverX64V3Clmul.Shim.StartK
