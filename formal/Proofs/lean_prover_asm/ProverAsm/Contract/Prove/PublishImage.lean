module

public import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Heavy

/-!
# The published run's start, from `proveImage` at the call of `cpu::prove`

`publish_start` takes `SharedCall`, whose image is `proveImageAll`. `PublishStart` is about `proveImage` only, and so is what its proof needs.

- `CallImage.of_sub`: the relation for fewer objects;
- `CallImage.imageHere`: the image at a call, as the setups take it;
- `ProveCall`: what `PublishStart` needs of the call; `SharedCall.proveCall`: `SharedCall` has it;
- **`publish_start_image`**: `PublishStart` from it.

**Open**: `ProveCall` is about the entry of `cpu::prove`. The image at the C entry does not give it: the run from there has to keep the image.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim (ProgramApart CpuProvePreGot)

@[expose] public section

/-- **What a call of `cpu::prove` has at its entry `m`**, for `proveImage`. All of it is at this entry, also `image`: it is not the image at the C entry.

`shared`, `inputs`, `hole` and `live` are `SharedCall`'s clauses, word for word. The other two:

- `image`: the loaded image at this call, as in `SharedCall`, but of `proveImage`: it says nothing of an object that only `proveImageAll` lists;
- `off`: the call's three objects and the shared memory have no byte that `proveImage` fixes. `SharedCall` says it of `proveImageAll`, and of the call's stack too; here the
  stack is off the image by `image`. -/
structure ProveCall [Kraken.Labels] (PR : ProgramRepr) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (H : BitVec 64 → Prop) (S : Nat)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop where
  shared : SharedAt (readyVocab tb cell off σs ms) S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] m
  inputs : InputsOff PR H (fun _ ↦ False) S σ program bl m
  hole : HoleUnmapped m.dmem
  image : CallImage proveImage σ tb off S 0 (fun _ ↦ False) 0 0 m
  off : ∀ q, (∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) ∨ HeldMem σ H q → ¬ InRegions proveImage.fixed q
  live : ∀ q, (scratchRet m S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) →
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

end

public section

variable [Kraken.Labels] {I J : Image} {tb cell buf : BitVec 64} {off n unit cap S : Nat} {σs σ : RtState} {ms m : MachineData} {R H : BitVec 64 → Prop}
  {rt : Runtime} {x : ProverAsm.Statement.Input} {PR : ProgramRepr} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- **The image at a call, for fewer objects.** -/
theorem CallImage.of_sub (h : CallImage J σ tb off n unit R buf cap m) (hs : I.Sub J) : CallImage I σ tb off n unit R buf cap m where
  link := h.link.of_sub hs
  file := h.file.of_sub hs
  loader := {
    got := fun l hx ↦ h.loader.got l (hs.got hx)
    weak := fun l hx ↦ h.loader.weak l (hs.weak hx)
    tls := fun l hx ↦ h.loader.tls l (hs.tls hx)
    scratch := h.loader.scratch
    cxa := h.loader.cxa }
  held := {
    held := fun r hr ↦ h.held.held r (append_sub hs.fixed hs.writable hr)
    cells := fun r hr ↦ h.held.cells r (hs.cells tb hr)
    cellsNoWrap := fun r hr ↦ h.held.cellsNoWrap r (hs.cells tb hr)
    cellsGot := fun r hr ↦ h.held.cellsGot r (hs.cells tb hr)
    cellsOff := fun r hr c hc ↦ h.held.cellsOff r (append_sub hs.fixed hs.writable hr) c (hs.cells tb hc)
    cellsApart := fun a ha b hb ↦ h.held.cellsApart a (hs.locals ha) b (hs.locals hb) }

/-- **The image at a call, as the setups take it.** `hpath`: std's path error is not at the address `0`. -/
theorem CallImage.imageHere (h : CallImage I σ tb off n unit R buf cap m) (hs : setupImage.Sub I) (hh : HoleUnmapped m.dmem) (hpath : addrOf hrkPathError ≠ 0) :
    ImageHere I n σ tb off m := by
  have key : ∀ r ∈ imageRegions I tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q := fun r hr ↦
    (List.mem_append.mp hr).elim (h.held.held r) (h.held.cells r)
  exact {
    sub := hs
    link := h.imageLink hpath
    file := h.file
    loader := h.loader
    image := fun r hr ↦ ⟨(key r hr).1, fun q hq ↦ ⟨((key r hr).2 q hq).1, ((key r hr).2 q hq).2.1⟩⟩
    hole := hh
    stk := fun q hq ⟨r, hr, hx⟩ ↦ ((key r hr).2 q hx).2.2 (.inr (.inr (.inr hq))) }

/-- **`SharedCall` has what `PublishStart` needs.** -/
theorem SharedCall.proveCall (h : SharedCall PR tb cell off σs ms H S σ program bl m) : ProveCall PR tb cell off σs ms H S σ program bl m where
  shared := h.shared
  inputs := h.inputs
  hole := h.hole
  image := h.image.of_sub prove_sub_all
  off := fun q hq ⟨r, hr, hx⟩ ↦ h.off q (hq.imp_left .inr) ⟨r, prove_sub_all.fixed hr, hx⟩
  live := h.live

/-- `proveImage`'s statics and thread-locals are shared memory. -/
private theorem prove_shared (ho : ScratchDtpoff off) (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H) {q : BitVec 64}
    (hq : InRegions (proveImage.writable ++ proveImage.cells tb) q) : H q := by
  obtain ⟨r, hr, hx⟩ := hq
  exact image_shared ho h ⟨r, append_sub prove_sub_all.writable (prove_sub_all.cells tb) hr, hx⟩

/-- The call's objects are off an image whose fixed bytes they do not have, and whose other bytes are shared memory. -/
private theorem callArgs_off {V : ExecVocab} {L : List (BitVec 64 × Nat)} (hs : SharedAt V S σ H L m) (hw : ∀ q, InRegions (I.writable ++ I.cells tb) q → H q)
    {o : BitVec 64 × Nat} (ho : o ∈ L) {q : BitVec 64} (hq : InRange o.1 o.2 q) (hf : ¬ InRegions I.fixed q) : ¬ InRegions (imageRegions I tb) q := by
  rintro ⟨r, hr, hx⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact hf ⟨r, hr, hx⟩
    · exact (hs.2 q (.inl (hw q ⟨r, List.mem_append_left _ hr, hx⟩))).2 o ho hq
  · exact (hs.2 q (.inl (hw q ⟨r, List.mem_append_right _ hr, hx⟩))).2 o ho hq

/-- The program is off the result, and the public input is off both. -/
private theorem call_objs (hpre : CpuProvePreGot shimRepr rt S σ x program bl ρ m) (ha : ProgramApart bl m) :
    (∀ q, InRange (reg m .rsi) 216 q → ¬ InRange (reg m .rdi) 296 q) ∧
      ∀ q, InRange (reg m .r8) 48 q → ¬ InRange (reg m .rsi) 216 q ∧ ¬ InRange (reg m .rdi) 296 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hobj, -⟩ := hpre
  have h1 := (hobj (reg m .rdi, 296) (by simp)).2.1
  have h2 := (hobj (reg m .rsi, 216) (by simp)).2.1
  have h3 := (hobj (reg m .r8, 48) (by simp)).2.1
  exact ⟨fun _ hq hx ↦ Fragment.not_apart h2 h1 hq hx ha.res,
    fun _ hq ↦ ⟨fun hx ↦ Fragment.not_apart h3 h2 hq hx ha.pub, fun hx ↦ Fragment.not_apart h3 h1 hq hx ha.pubRes⟩⟩

/-- **The published run's start at a call of `cpu::prove`**, from `proveImage` at that call (`ProveCall`), not at the C entry. The other premises are `publish_start`'s. -/
theorem publish_start_image (hpre : CpuProvePreGot shimRepr rt S σ x program bl ρ m)
    (h : ProveCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H S σ program bl m) (ha : ProgramApart bl m) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpath : addrOf hrkPathError ≠ 0) : PublishStart rt tb off S x program bl ρ σ H m := by
  obtain ⟨hr, hi⟩ := call_objs hpre ha
  have hw := fun q ↦ prove_shared (q := q) h.image.loader.scratch h.shared.1
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, hgot, -⟩ := id hpre
  exact {
    pre := hpre
    rate := hρ
    shared := ⟨vocab_restart h.shared.1, h.shared.2⟩
    inputs := h.inputs
    image := h.image.imageHere setup_sub_prove h.hole hpath
    objs := fun o ho q hq ↦ callArgs_off h.shared hw ho hq (h.off q (.inl ⟨o, ho, hq⟩))
    stack := stackOff_of_bytes hrt fun q hq ↦ h.live q (.inl hq)
    got := hgot.2
    fixed := fun q hq ↦ h.off q (.inr hq)
    prog := fun q hq ↦ h.live q (.inr ⟨(reg m .rsi, 216), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩)
    result := hr
    input := fun q hq ↦ h.live q (.inr ⟨(reg m .r8, 48), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩)
    inputGot := ha.pubGot
    inputOff := hi }

end

#guard_axioms CallImage.of_sub
#guard_axioms CallImage.imageHere
#guard_axioms SharedCall.proveCall
#guard_axioms publish_start_image

end ProverAsm.Contract.Prove.EntryImage
