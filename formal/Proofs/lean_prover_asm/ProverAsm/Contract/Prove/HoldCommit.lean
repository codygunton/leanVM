module

public import ProverAsm.Layout.X64.Build.PoolStart
public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Contract.Prove.ImageCommit
import ProverAsm.Heavy

/-!
# `ImageSource` at the commitment's start, from the held bytes

`HeldTo` says that the run from Prove's entry to a state of `prove_execution` left the bytes that the image fixes
alone, and that they are off the memory that the code there writes. `imageSource_of_held` gives `ImageSource` from it
and from Prove's image.

- `HeldTo.of_at`: from `Held` and `HeldAt`, up to the first dispatch (directive 118);
- `HeldTo.build`: across `layout::build` (118 to 2656), which dispatches.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches claimOnceSlot PoolReady DispatchMem DispatchRt)
open ProverAsm.Commit.X64.Keep (ImageAt ImageKept ImageSource RunOff OffHeap)
open ProverAsm.Contract.Commit.Merkle (absorbTables)

@[expose] public section

section
variable {cold : Option Nat}
variable [Host] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {sc : Scratches}

/-- The regions of the image that `ImageSource` speaks of: `absorb`'s tables but `keccak_f`'s round constants, the GOT
slot of `__errno_location`, `SCRATCH`'s `tls_index`, the jump table of the gathered pass's job, and the `call_mut` slot
of the sink's closure. -/
def commitRegions : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions (absorbTables.filter fun t ↦ t.1 != ProverAsm.Statement.Keccak.rcLabel) ++
    [(gotAddr "__errno_location", 8), (addrOf scratchTlsIndexLabel, 16), (addrOf ".LJTI627_0", 16), claimOnceSlot]

/-- **The read-only bytes that the commitment asks of the image.** -/
def commitHeld (q : BitVec 64) : Prop := InRegions commitRegions q

theorem table_region {t : Label × List UInt8} (ht : t ∈ absorbTables) (hl : t.1 ≠ ProverAsm.Statement.Keccak.rcLabel) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ commitRegions :=
  List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr hl⟩, rfl⟩)

theorem errno_region : (gotAddr "__errno_location", 8) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem index_region : (addrOf scratchTlsIndexLabel, 16) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem runJt_region : (addrOf ".LJTI627_0", 16) ∈ commitRegions := List.mem_append_right _ (by simp)
theorem claim_region : claimOnceSlot ∈ commitRegions := List.mem_append_right _ (by simp)

theorem commitRegions_fixed {r : BitVec 64 × Nat} (hr : r ∈ commitRegions) : r ∈ proveImageAll.fixed := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (I := proveImageAll) (absorb_mem (List.mem_filter.mp ht).1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h0 | h0 | h0 | h0 <;> rw [h0]
    · exact got_fixed (I := proveImageAll) errno_mem
    · exact tls_fixed (I := proveImageAll) scratch_mem
    · exact jump_fixed (I := proveImageAll) runClosure_jump
    · exact slot_fixed (I := proveImageAll) (s := (ProverAsm.Statement.Commit.X64.claimOnceVtableLabel,
        ProverAsm.Statement.Commit.X64.vtableCallMut, ProverAsm.Statement.Commit.X64.claimOnceClosureLabel)) claim_mem

theorem commitHeld_fixed {q : BitVec 64} (h : commitHeld q) : InRegions proveImageAll.fixed q :=
  let ⟨r, hr, hin⟩ := h; ⟨r, commitRegions_fixed hr, hin⟩

/-- A byte that the image fixes: read-only data, a GOT slot or a `tls_index`. -/
def FixedByte (q : BitVec 64) : Prop := InRegions proveImageAll.fixed q

/-- **What the run gives at a state `m0` of `prove_execution`'s body**, with the runtime at `σ0`, for the bytes that the
image fixes. `S` is the stack below its frame.

- `same`: they are as at Prove's entry `m`;
- `heap`: they are none of the runtime's and in no live heap block;
- `stack`: they are not in the stack and the frame;
- `workers`: they are not in a thread-local byte of the pool's threads. -/
structure HeldTo (m : MachineData) (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) : Prop where
  same : ∀ q, FixedByte q → m0.dmem.get? q = m.dmem.get? q
  heap : ∀ q, FixedByte q → OffHeap σ0 q
  stack : ∀ q, FixedByte q → ¬ scratch m0 S q ∧ ¬ Fragment.InFrag m0 2888 q
  workers : ∀ i < T, ∀ q, TlsByte sc i q → ¬ FixedByte q

/-- **`HeldTo` from the held set `H`**, which has the image's bytes and hides no block with one of them. `mx` is a
state at the entry of the function whose stack has the frame. -/
theorem HeldTo.of_at {H : HoldSet} {σx : RtState} {mx : MachineData} {Sx : Nat} (hx : HeldAt H Sx σx mx)
    (h : ProverAsm.Runtime.Held H σ0 m0.dmem) (hd : H.d₀ = m.dmem) (hF : ∀ q, FixedByte q → H.F q ∧ ¬ InHole q)
    (hL : ∀ b ∈ H.L, ∀ q, FixedByte q → ¬ InRange b.1 b.2 q)
    (hs : ∀ q, scratch m0 S q ∨ Fragment.InFrag m0 2888 q → scratchRet mx Sx q)
    (hw : ∀ i < T, ∀ q, TlsByte sc i q → ¬ FixedByte q) : HeldTo m S σ0 T sc m0 where
  same q hq := hd ▸ h.same q (hF q hq).1
  heap q hq := ⟨h.own q (hF q hq).1 (hF q hq).2, fun b hb ↦ by
    by_cases hbL : b ∈ H.L
    · exact hL b hbL q hq
    · exact h.not_live hb hbL (hF q hq).1⟩
  stack q hq := ⟨fun hx' ↦ hx.stack q (hF q hq).1 (hs q (.inl hx')), fun hx' ↦ hx.stack q (hF q hq).1 (hs q (.inr hx'))⟩
  workers := hw

theorem fixedByte_isSome (h : CallImage proveImageAll σ tb off n unit R buf cap m) {q : BitVec 64} (hq : FixedByte q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := hq
  exact BarFix.mapped (h.held.held r (List.mem_append_left _ hr)).1 hq

theorem HeldTo.isSome (hR : HeldTo m S σ0 T sc m0) (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    {q : BitVec 64} (hq : FixedByte q) : (m0.dmem.get? q).isSome := by
  rw [hR.same q hq]
  exact fixedByte_isSome h hq

/-! ## Across a stage that dispatches -/

/-- **A dispatch writes no byte that the image fixes.** `pool` and `wp` are the warm pool's. -/
theorem fixed_off_dispatch (h : CallImage proveImageAll σ tb off n unit R buf cap m) (hR : HeldTo m S σ0 T sc m0)
    {pool wp : BitVec 64} (hP : PoolAtStart cold σ0 T pool wp cell sc m0.dmem) {q : BitVec 64} (hq : FixedByte q) :
    ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  have hlive := (hR.heap q hq).2
  have hline : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun i hi hx ↦ by
    by_cases h0 : 0 < (sc.lines i).2
    · exact hlive _ ((hP.tls i hi).2.1 h0) hx
    · have : (lineBlock (sc.lines i)).2 = 0 := by
        show lineBytes * (sc.lines i).2 = 0
        rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
      unfold InRange at hx
      omega
  rintro (hx | hx | hx | ((⟨hT, hx⟩ | ⟨hT, hx⟩)) | hx)
  · exact (hR.stack q hq).1 hx
  · exact (hR.heap q hq).1 hx
  · exact ProverAsm.Runtime.not_none_of_some (hR.isSome h hq) hx
  · obtain ⟨h1, h2, h3, -⟩ := hP.live hT
    rcases hx with hx | hx | ⟨i, hi, ho, hx⟩
    · exact hlive _ h1 hx
    · exact hlive _ h2 hx
    · exact hlive _ (h3 i hi ho).1 (inRange_parker hx)
  · obtain ⟨-, -, -, h4⟩ := hP.live hT
    rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact hlive _ (h4 i h0 hi).1 hx
    · exact hR.workers i hi q (.inr (.inr ⟨h0, hx⟩)) hq
    · obtain ⟨r, hr, hin⟩ := hq
      exact h.link.off r hr (addrOf l.1, l.2) (List.mem_map.mpr ⟨l, (by decide +kernel :
        ∀ l ∈ startStatics, l ∈ proveImageAll.statics) l hl, rfl⟩) q hin hx
    · exact hR.workers i hi q (.inr (.inl hx)) hq
  · rcases hx with ⟨i, hi, hx | hx⟩ | hx | hx
    · exact hR.workers i hi q (.inl hx) hq
    · exact hline i hi hx
    · exact (hR.heap q hq).1 hx
    · exact ProverAsm.Runtime.not_none_of_some (hR.isSome h hq) hx

/-- **Across `layout::build`** (118 to 2656), from the parts of `BuildPostTabs`: `hrt`, `hs` and `hr`. The blocks
`taken`
that it frees are live at its start. -/
theorem HeldTo.build (h : CallImage proveImageAll σ tb off n unit R buf cap m) (hR : HeldTo m S σ0 T sc m0)
    {rt : Runtime} {pool wp : BitVec 64} (hP : PoolReady σ0 T pool wp cell sc m0.dmem) {σ1 : RtState}
    {m1 : MachineData} {taken : List (BitVec 64 × Nat)} (ht : ∀ b ∈ taken, b ∈ σ0.live) {lines' : Nat → BitVec 64 × Nat}
    {W : BitVec 64 → Prop} (hW : ∀ q, FixedByte q → ¬ W q)
    (hrt : DispatchRt rt σ0 σ1 pool wp cell T sc taken lines' m0 m1)
    (hs : SameOutside m0.dmem m1.dmem fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨ InRegions taken q ∨ W q)
    (hr : rspOf m1 = rspOf m0) : HeldTo m S σ1 T { sc with lines := lines' } m1 := by
  have hD : ∀ q, FixedByte q → ¬ DispatchMem S σ0 pool wp T sc m0 q := fun q hq ↦ fixed_off_dispatch (cold := none) h hR
      hP hq
  have hF : ∀ q, FixedByte q → ¬ InRegions taken q := fun q hq ⟨b, hb, hin⟩ ↦ (hR.heap q hq).2 b (ht b hb) hin
  have hM : ∀ q, FixedByte q → ¬ RtMem σ0 T sc.lines m0.dmem q := fun q hq hx ↦ by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact hD q hq (.inr (.inl hx))
    · exact hD q hq (.inr (.inr (.inl hx)))
    · exact hD q hq (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  refine ⟨fun q hq ↦ (hs q fun hx ↦ ?_).trans (hR.same q hq), fun q hq ↦ ⟨fun ho ↦ ?_, fun b hb hin ↦ ?_⟩,
    fun q hq ↦ ?_, hR.workers⟩
  · exact hx.elim (hD q hq) fun hx ↦ hx.elim (hF q hq) (hW q hq)
  · rcases hrt.2.2.2.2.2.2.1 q ho with hx | hx | ⟨b, hb, hin⟩
    · exact (hR.heap q hq).1 hx
    · exact hM q hq (.inr (.inl hx))
    · rcases List.mem_append.mp hb with hb | hb
      · exact hF q hq ⟨b, hb, hin⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact hM q hq (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  · by_cases hb0 : b ∈ σ0.live
    · exact (hR.heap q hq).2 b hb0 hin
    · exact (hrt.2.2.2.2.2.1 b hb hb0 q hin).elim (hM q hq) (hF q hq)
  · unfold scratch Fragment.InFrag Fragment.fragBase
    rw [hr]
    exact hR.stack q hq

/-- **The linked file's part, in memory that keeps the held bytes.** -/
theorem imageAt_held {d d' : DataMem} (h : ImageAt T d) (hs : ∀ q, commitHeld q → d'.get? q = d.get? q) :
    ImageAt T d' := by
  have hidx : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q → d'.get? q = d.get? q :=
    fun q hq ↦ hs q ⟨_, index_region, hq⟩
  exact { h with
    runJt := ⟨h.runJt.1, fun i hi ↦ by
      obtain ⟨v, hw, he⟩ := h.runJt.2 i hi
      have hi' : i < 4 := hi
      refine ⟨v, hw.of_agree fun k hk ↦ ?_, he⟩
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hs _ ⟨_, runJt_region, ProverAsm.Runtime.inRange_add (by omega)⟩⟩
    tab := fun t ht hl ↦ ⟨⟨fun i hi ↦ (hs _ ⟨_, table_region ht hl, ProverAsm.Runtime.inRange_add hi⟩).trans
      ((h.tab t ht hl).1.1 i hi), (h.tab t ht hl).1.2⟩, (h.tab t ht hl).2⟩
    errnoOne := fun hT ↦ ⟨fun i hi ↦ by
      rw [hs _ ⟨_, errno_region, ProverAsm.Runtime.inRange_add hi⟩]
      exact (h.errnoOne hT).1 i hi, (h.errnoOne hT).2⟩
    index := ⟨fun i hi ↦ by
      rw [hidx _ (ProverAsm.Runtime.inRange_add hi)]
      exact h.index.1 i hi, h.index.2.1, h.index.2.2.of_agree fun i hi ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact hidx _ (ProverAsm.Runtime.inRange_add (by omega))⟩ }

/-- **`ImageSource` at the commitment's start**, from Prove's image at the entry `m` and `HeldTo`. -/
theorem imageSource_of_held (h : CallImage proveImageAll σ tb off n unit R buf cap m) (hR : HeldTo m S σ0 T sc m0)
    (ht : sc.tbs 0 = tb) (hoff : sc.off = off) (hc : cell = tb + addrOf workerIdDtpoffLabel) :
    ImageSource S σ0 T cell sc m0 := by
  have fx : ∀ {r : BitVec 64 × Nat}, r ∈ commitRegions → ∀ {q}, InRange r.1 r.2 q → FixedByte q := fun hr _ hq ↦
    ⟨_, commitRegions_fixed hr, hq⟩
  have run : ∀ {r : BitVec 64 × Nat}, r ∈ commitRegions → RunOff S σ0 T sc m0 r := fun hr ↦
    ⟨fun q hq ↦ hR.stack q (fx hr hq), fun q hq ↦ hR.heap q (fx hr hq),
      fun q hq i hi hx ↦ hR.workers i hi q hx (fx hr hq)⟩
  refine ⟨imageAt_held (imageAt_of h.link h.file h.loader h.held T) fun q ⟨_, hr, hq⟩ ↦ hR.same q (fx hr hq), ?_⟩
  exact {
    tab := fun t ht' hl ↦ run (table_region ht' hl)
    slot := run claim_region
    errnoOne := fun _ ↦ run errno_region
    errnoCell := fun _ q hq hx ↦ (fixed_cells h.held h.loader.scratch (got_fixed errno_mem) hq).2 (hc ▸ hx)
    index := run index_region
    runJt := run runJt_region
    dtpoff := by rw [hoff]; exact h.loader.scratch
    inTask := fun n ↦ by rw [ht]; exact h.held.inTaskImage n
    inTaskIndex := by rw [ht]; exact h.held.inTask_index
    inTaskRunJt := by rw [ht]; exact h.held.inTask_runJt
    inTaskRead := by rw [ht]; exact h.held.inTask_read }

end

end

#guard_axioms HeldTo.of_at
#guard_axioms HeldTo.build
#guard_axioms imageSource_of_held

end ProverAsm.Contract.Prove.EntryImage
