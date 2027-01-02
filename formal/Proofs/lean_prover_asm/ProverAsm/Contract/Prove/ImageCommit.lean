module

public import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# The loaded image at the commitment's start

`ImageSource` (`Commit/X64/Keep/ImageSource.lean`) is what the commitment's proofs read of the image at their start
`m0`. `CallImage.imageSource` gives it from Prove's image at the entry `m`, cold or warm, and from what the code between
the two states keeps (`RunTo`).

**Open.** No theorem gives `RunTo`: the contracts of the code before the commitment (`ProveExecutionPre`,
`BuildPostTabs`)
do not have its clauses. Each clause speaks of the run only, not of the linked file. The pieces compose
(`RunSeg.trans`), so each stage before the commitment owes a `RunSeg` of its own.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches claimOnceSlot)
open ProverAsm.Commit.X64.Keep (ImageAt ImageKept ImageSource RunOff imageBytes)

@[expose] public section

section
variable [Host] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {sc : Scratches}

/-- The byte `q` is the runtime's, unmapped or in a live heap block, at the state `m` with the runtime at `σ`. Only such
a byte can come to the runtime or into a heap block: what the prover's own code writes gives the runtime nothing. -/
def SrcByte (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ ∃ b ∈ σ.live, InRange b.1 b.2 q

/-- The byte `q` is the runtime's, unmapped, in a live heap block, or one of `Z`, at the state `m` with the runtime at
`σ`. `Z` is the memory that the prover's own code may write at any time: `CallZ`. -/
def HeapByte (Z : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ (∃ b ∈ σ.live, InRange b.1 b.2 q) ∨ Z q

omit [Host] in
theorem SrcByte.heap {Z : BitVec 64 → Prop} {q : BitVec 64} (h : SrcByte σ m q) : HeapByte Z σ m q :=
  h.imp_right (·.imp_right .inl)

/-- **What one piece of the run keeps, but for the hole**, from `m` with the runtime at `σ` to `m'` with the runtime at
`σ'`:

- `own`, `live`, `gone`: the runtime's memory, the live heap blocks and the unmapped bytes at the end are `SrcByte`s of
  the start. So a call may take back a block that was live, as `free` does, but no byte of `Z`;
- `same`: memory changes only in the `HeapByte`s. -/
structure HeapSeg (Z : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (σ' : RtState) (m' : MachineData) : Prop where
  own : ∀ q, σ'.own q → SrcByte σ m q
  live : ∀ b ∈ σ'.live, ∀ q, InRange b.1 b.2 q → SrcByte σ m q
  gone : ∀ q, (m'.dmem.get? q).isNone → SrcByte σ m q
  same : SameOutside m.dmem m'.dmem (HeapByte Z σ m)

/-- **What one piece of the run keeps**: `HeapSeg`, and the hole stays unmapped, for `CommitPre`'s last clause. -/
structure RunSeg (Z : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (σ' : RtState) (m' : MachineData) : Prop
    extends HeapSeg Z σ m σ' m' where
  hole : HoleKept m m'

omit [Host] in
theorem RunSeg.refl (Z : BitVec 64 → Prop) (σ : RtState) (m : MachineData) : RunSeg Z σ m σ m where
  own _ h := .inl h
  live b hb _ h := .inr (.inr ⟨b, hb, h⟩)
  gone _ h := .inr (.inl h)
  same _ _ := rfl
  hole _ _ h := h

omit [Host] in
/-- A byte of the end's `SrcByte`s is one of the start's. -/
theorem HeapSeg.src {Z : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h : HeapSeg Z σ m σ1 m1) {q : BitVec 64}
    (hq : SrcByte σ1 m1 q) : SrcByte σ m q := by
  rcases hq with hq | hq | ⟨b, hb, hin⟩
  · exact h.own q hq
  · exact h.gone q hq
  · exact h.live b hb q hin

omit [Host] in
/-- **A byte that no heap block and no part of the runtime had** at the start is mapped at the end, and is still none of
the runtime's and in no live block. The prover's own code may have written it. -/
theorem HeapSeg.offHeap {Z : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h : HeapSeg Z σ m σ1 m1)
    {q : BitVec 64}
    (hq : ¬ SrcByte σ m q) :
    (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q :=
  ⟨by_contra fun hn => hq (h.gone q (by simpa using hn)), fun ho => hq (h.own q ho),
    fun b hb hin => hq (h.live b hb q hin)⟩

omit [Host] in
/-- A byte of the end's `HeapByte`s is one of the start's. -/
theorem HeapSeg.back {Z : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h : HeapSeg Z σ m σ1 m1) {q : BitVec 64}
    (hq : HeapByte Z σ1 m1 q) : HeapByte Z σ m q := by
  rcases hq with hq | hq | hq | hq
  · exact (h.own q hq).heap
  · exact (h.gone q hq).heap
  · exact (h.src (.inr (.inr hq))).heap
  · exact .inr (.inr (.inr hq))

omit [Host] in
theorem HeapSeg.mono {Z Z' : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h : HeapSeg Z σ m σ1 m1)
    (hZ : ∀ q, Z q → Z' q) : HeapSeg Z' σ m σ1 m1 :=
  ⟨h.own, h.live, h.gone, h.same.mono fun q hq => hq.imp_right (·.imp_right (·.imp_right (hZ q)))⟩

omit [Host] in
/-- **Two pieces, one after the other.** -/
theorem HeapSeg.trans {Z : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h1 : HeapSeg Z σ m σ1 m1)
    (h2 : HeapSeg Z σ1 m1 σ0 m0) : HeapSeg Z σ m σ0 m0 :=
  ⟨fun q hq => h1.src (h2.own q hq), fun b hb q hq => h1.src (h2.live b hb q hq),
    fun q hq => h1.src (h2.gone q hq), fun q hq => (h2.same q fun hx => hq (h1.back hx)).trans (h1.same q hq)⟩

omit [Host] in
/-- **Two pieces, one after the other.** So each stage before the commitment can give its own piece. -/
theorem RunSeg.trans {Z : BitVec 64 → Prop} {σ1 : RtState} {m1 : MachineData} (h1 : RunSeg Z σ m σ1 m1)
    (h2 : RunSeg Z σ1 m1 σ0 m0) : RunSeg Z σ m σ0 m0 :=
  ⟨h1.toHeapSeg.trans h2.toHeapSeg, fun q hx hq => h2.hole q hx (h1.hole q hx hq)⟩

omit [Host] in
/-- **The hole is unmapped at the end**, as the entry's `EntryPre` says it is at the start. -/
theorem RunSeg.holeUnmapped {Z : BitVec 64 → Prop} (h : RunSeg Z σ m σ0 m0) (hm : HoleUnmapped m.dmem) :
    HoleUnmapped m0.dmem := fun q hq => h.hole q hq (hm q hq)

/-- **What the prover's own code may write**: the call's objects, with the entry's `n` bytes of stack; the writable
statics; and the dispatcher's thread-locals. -/
def CallZ (tb : BitVec 64) (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  CallByte n unit R buf cap m q ∨ InRegions proveImageAll.writable q ∨ InRegions (proveImageAll.cells tb) q

/-- **What the code from the entry `m` to the commitment's start `m0` gives**, the runtime from `σ` to `σ0`, for the
memory `Z` that the prover's own code writes:

- `off`: `Z` holds no byte that the image fixes (`callZ_off`, for `CallZ`);
- `seg`: what the run keeps (`RunSeg`);
- `stack`: the commitment's frame and stack are in the entry's `n` bytes of stack;
- `workers`: the thread-local bytes of a worker, but the dispatcher's, are none that the image fixes. A worker's block
  that is made after the entry comes from the runtime's memory or from unmapped memory (`fixed_new`). -/
structure RunTo (Z : BitVec 64 → Prop) (σ : RtState) (n : Nat) (m : MachineData) (S : Nat) (σ0 : RtState) (T : Nat)
    (sc : Scratches) (m0 : MachineData) : Prop where
  off : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q
  seg : RunSeg Z σ m σ0 m0
  stack : ∀ q, scratch m0 S q ∨ Fragment.InFrag m0 2888 q → scratchRet m n q
  workers : ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q

/-- **A `HeapByte` of the entry is no byte that the image fixes**, if `Z` has none. -/
theorem fixed_new {Z : BitVec 64 → Prop} (h : HeldApart proveImageAll σ tb n unit R buf cap m)
    (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q) {q : BitVec 64} (hq : HeapByte Z σ m q) :
    ¬ InRegions proveImageAll.fixed q := fun ⟨r, hr, hin⟩ => by
  obtain ⟨hmap, hoff⟩ := h.held r (List.mem_append_left _ hr)
  rcases hq with hq | hq | ⟨b, hb, hq⟩ | hq
  · exact (hoff q hin).1 hq
  · have hm := BarFix.mapped hmap hin
    rw [Option.isNone_iff_eq_none.mp hq] at hm
    cases hm
  · exact (hoff q hin).2.1 b hb hq
  · exact hZ q hq ⟨r, hr, hin⟩

/-- **The memory that the prover's own code writes holds no byte that the image fixes.** -/
theorem callZ_off (h : HeldApart proveImageAll σ tb n unit R buf cap m) (hl : LinkOk proveImageAll) {q : BitVec 64}
    (hq : CallZ tb n unit R buf cap m q) : ¬ InRegions proveImageAll.fixed q := fun ⟨r, hr, hin⟩ => by
  rcases hq with hq | ⟨w, hw, hq⟩ | ⟨c, hc, hq⟩
  · exact ((h.held r (List.mem_append_left _ hr)).2 q hin).2.2 hq
  · exact hl.off r hr w hw q hin hq
  · exact h.cellsOff r (List.mem_append_left _ hr) c hc q hin hq

/-- A region that the image fixes is off the dispatcher's `SCRATCH` and `WORKER_ID`. -/
theorem fixed_cells (h : HeldApart proveImageAll σ tb n unit R buf cap m) (ho : ScratchDtpoff off)
    {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRange (scratchCell tb off) scratchCellBytes q ∧ ¬ InRange (tb + addrOf workerIdDtpoffLabel) 8 q := by
  have hs : (scratchDtpoffLabel, scratchCellBytes) ∈ proveImageAll.locals := by decide +kernel
  have hw : (workerIdDtpoffLabel, 8) ∈ proveImageAll.locals := by decide +kernel
  refine ⟨fun hx => ?_, h.cellsOff r (List.mem_append_left _ hr) _ (List.mem_map.mpr ⟨_, hw, rfl⟩) q hq⟩
  unfold scratchCell at hx
  rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from ho] at hx
  exact h.cellsOff r (List.mem_append_left _ hr) _ (List.mem_map.mpr ⟨_, hs, rfl⟩) q hq hx

/-- **A region that the image fixes, in the run** (`RunOff`). -/
theorem RunTo.runOff {Z : BitVec 64 → Prop} (hR : RunTo Z σ n m S σ0 T sc m0)
    (h : HeldApart proveImageAll σ tb n unit R buf cap m) (ho : ScratchDtpoff off) (ht : sc.tbs 0 = tb)
    (hoff : sc.off = off) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) : RunOff S σ0 T sc m0 r where
  stack q hq := by
    have hc := ((h.held r (List.mem_append_left _ hr)).2 q hq).2.2
    exact ⟨fun hx => hc (.inr (.inr (.inr (hR.stack q (.inl hx))))),
      fun hx => hc (.inr (.inr (.inr (hR.stack q (.inr hx)))))⟩
  heap q hq := ⟨fun hx => fixed_new h hR.off (hR.seg.own q hx).heap ⟨r, hr, hq⟩,
    fun b hb hin => fixed_new h hR.off (hR.seg.live b hb q hin).heap ⟨r, hr, hq⟩⟩
  tls q hq i hi hx := by
    by_cases h0 : 0 < i
    · exact hR.workers i h0 hi q hx ⟨r, hr, hq⟩
    · obtain rfl : i = 0 := by omega
      obtain ⟨h1, h2⟩ := fixed_cells h ho hr hq
      rcases hx with hx | hx | hx
      · rw [ht, hoff] at hx; exact h1 hx
      · rw [ht] at hx; exact h2 hx
      · exact absurd hx.1 (Nat.lt_irrefl 0)

/-- The bytes that `ImageAt` states are among those that the image fixes. -/
theorem imageBytes_fixed {r : BitVec 64 × Nat} (hr : r ∈ imageBytes) : r ∈ proveImageAll.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (I := proveImageAll) (absorb_mem ht)
  · rcases List.mem_cons.mp hr with h0 | hr
    · rw [h0]
      exact got_fixed (I := proveImageAll) errno_mem
    · rcases List.mem_cons.mp hr with h0 | hr
      · rw [h0]
        exact tls_fixed (I := proveImageAll) scratch_mem
      · rw [List.mem_singleton.mp hr]
        exact jump_fixed (I := proveImageAll) runClosure_jump

/-- **`ImageSource` at the commitment's start**, from Prove's image at the entry and `RunTo`. The commitment's scratches
have the entry's thread block `tb` and offset `off`, and `cell` is the dispatcher's `WORKER_ID`, as `PoolReady` says. -/
theorem CallImage.imageSource (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    {Z : BitVec 64 → Prop} (hR : RunTo Z σ n m S σ0 T sc m0) (ht : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hc : cell = tb + addrOf workerIdDtpoffLabel) : ImageSource S σ0 T cell sc m0 := by
  have run : ∀ {r : BitVec 64 × Nat}, r ∈ proveImageAll.fixed → RunOff S σ0 T sc m0 r := fun hr =>
    hR.runOff h.held h.loader.scratch ht hoff hr
  refine ⟨(imageAt_of h.link h.file h.loader h.held T).of_same fun r hr q hq =>
    hR.seg.same q fun hx => fixed_new h.held hR.off hx ⟨r, imageBytes_fixed hr, hq⟩, ?_⟩
  exact {
    tab := fun t ht' _ => run (table_fixed (I := proveImageAll) (absorb_mem ht'))
    slot := run (slot_fixed (I := proveImageAll) (s := (ProverAsm.Statement.Commit.X64.claimOnceVtableLabel, ProverAsm.Statement.Commit.X64.vtableCallMut, ProverAsm.Statement.Commit.X64.claimOnceClosureLabel)) claim_mem)
    errnoOne := fun _ => run (got_fixed (I := proveImageAll) errno_mem)
    errnoCell := fun _ q hq hx => (fixed_cells h.held h.loader.scratch (got_fixed (I := proveImageAll) errno_mem) hq).2 (hc ▸ hx)
    index := run (tls_fixed (I := proveImageAll) scratch_mem)
    runJt := run (jump_fixed (I := proveImageAll) runClosure_jump)
    dtpoff := by rw [hoff]; exact h.loader.scratch
    inTask := fun n => by rw [ht]; exact h.held.inTaskImage n
    inTaskIndex := by rw [ht]; exact h.held.inTask_index
    inTaskRunJt := by rw [ht]; exact h.held.inTask_runJt
    inTaskRead := by rw [ht]; exact h.held.inTask_read }

end

end

#guard_axioms RunSeg.trans
#guard_axioms HeapSeg.offHeap
#guard_axioms fixed_new
#guard_axioms callZ_off
#guard_axioms RunTo.runOff
#guard_axioms CallImage.imageSource

end ProverAsm.Contract.Prove.EntryImage
