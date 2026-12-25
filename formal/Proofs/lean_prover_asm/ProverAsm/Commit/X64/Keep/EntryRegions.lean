module

public import ProverAsm.Commit.X64.Keep.EntryOff
public import ProverAsm.Contract.Commit.CommitEntry

/-!
# `commit_keeping`'s call of `transform`: the entry's regions

The regions `TransformEntryAt` adds to `TransformPre`'s are the sink's `call` slot, a word of the sink's vtable, and
the jump table `jt` of the gathered passes.

- `jt_byte`: the table's bytes are protected (`Prot`), no byte that the fragment writes of its frame, no byte that a
  dispatch reads. From `TableInPlace` (`CommitEntry`); `CommitPre` does not name the table;
- `jt_kept`: they keep their values from the start to the call (`FragSame`);
- `regItem_sinkSlot`: the slot is a region of protected bytes;
- `callRo`: the call's `RegionsRo` with the slot and the table among the read-only regions (`RegionsRo.insert`).
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

@[expose] public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat}

/-- **One more read-only region**: `t`, off the stack, none of the runtime's, apart from the GOT slots and from each
writable region. -/
theorem RegionsRo.insert {rs ts : List (BitVec 64 × Nat)} {t : BitVec 64 × Nat} (h : RegionsRo σ m S rs ts)
    (ht : OffStack m S t.1 t.2 ∧ (∀ i < t.2, ¬ σ.own (off t.1 i)) ∧ GotApart t.1 t.2)
    (htr : ∀ r ∈ rs, Apart t.1 t.2 r.1 r.2) : RegionsRo σ m S rs (t :: ts) := by
  refine ⟨h.1, fun r hr ↦ ?_, fun r hr r' hr' ↦ ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ht
    · exact h.2.1 r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact htr r' hr'
    · exact h.cross hr hr'

end

end ProverAsm.Statement.Commit.X64

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-! ## Bytes at the start -/

/-- No byte of the frame's slots is one of `CommitPre`'s regions. -/
theorem frame_not_rs (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : InRegions (proveCommitLoc.frame m0) q) {r : BitVec 64 × Nat} (hr : r ∈ rsK sc m0 msg)
    (hin : InRange r.1 r.2 q) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  exact hap q hq ⟨r, hr, hin⟩

/-- A callee's stack bytes, entered at the frame's base with `Sr + 8 ≤ S` bytes, are protected. -/
theorem prot_callee (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64} (hs : scratchRet d Sr q) :
    Prot σ0 T sc m0 q :=
  let ⟨h1, h2⟩ := callee_old h hSr hd hs
  ⟨h1, h2, h.2.2.1.stackScratch (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hs)⟩

/-- **A region of protected bytes at a call** entered at the frame's base (`RegItem`): off the start's stack and the
GOT slots, so off the callee's stack and none of the runtime's. -/
theorem regItem_prot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hos : OffStack m0 S r.1 r.2) (hg : GotApart r.1 r.2)
    (hP : ∀ q, InRange r.1 r.2 q → Prot σ0 T sc m0 q) : RegItem σ Sr d r :=
  ⟨hos.callee h.2.2.2.1.1 hSr hd, fun _ hi ↦ (hP _ (inRange_add _ hi)).not_own hrt, hg⟩

/-- The bytes a dispatch reads at the call are bytes it reads at the start: the pool's memory only shrinks. -/
theorem reads_start {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell d.dmem q) : DispatchReads pool wp T cell m0.dmem q :=
  hq.imp_left (hrt.2.2.2.1 q)

/-! ## The jump table -/

section
variable {jt : Label × List UInt8}

/-- The jump table's region: its label's address and its bytes. -/
abbrev jtR (jt : Label × List UInt8) : BitVec 64 × Nat := ((Kraken.label! jt.1).toBitVec, jt.2.length)

/-- **A byte of the jump table** at the start: protected, none that the fragment writes of its frame, and no byte a
dispatch reads. -/
theorem jt_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hj : TableInPlace proveCommitLoc jt cell S σ0 T pool wp sc msg m0) {q : BitVec 64}
    (hq : InRange (jtR jt).1 (jtR jt).2 q) :
    Prot σ0 T sc m0 q ∧ ¬ SlotW m0 q ∧ ¬ DispatchReads pool wp T cell m0.dmem q := by
  have hmem : jtR jt ∈ ProverAsm.Statement.tableRegions [jt] := List.mem_singleton_self _
  have hreg : InRegions (ProverAsm.Statement.tableRegions [jt]) q := ⟨_, hmem, hq⟩
  obtain ⟨hos, hno, -⟩ := hj.regions.entry (List.mem_append_right _ hmem)
  refine ⟨?_, ?_, fun hd ↦ hj.shared q hd hreg⟩
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hos.1 hq
    exact ⟨hno i hi, (hj.rodata _ hmem).1 i hi, fun hs ↦ hj.scratch _ hs hreg⟩
  · rintro (hb | ⟨r, hr, hin⟩)
    · -- the callees' return slot is on the stack
      have hstk : StackOk m0 S := h.2.2.2.1.1
      have hsub := Fragment.sub_toNat hstk.1
      have hS0 := hstk.1
      have hfb := Fragment.fragBase_toNat h.2.2.1.1
      have h8 : 8 ≤ (rspOf m0).toNat := h.2.2.1.1
      have hl := (rspOf m0).isLt
      rw [inRange_iff (by rw [hfb]; omega), hfb] at hb
      rw [inRange_iff hos.1] at hq
      have hap := hos.2
      unfold Apart at hap
      rw [hsub] at hap
      omega
    · rcases List.mem_append.mp hr with hr | hr
      · exact hj.frame q ⟨r, hr, hin⟩ hreg
      · have hrw : r ∈ rwK sc m0 msg := List.mem_append_left _ (List.mem_cons_of_mem _ hr)
        exact not_both_of_apart (hj.regions.cross hmem hrw) hos.1
          (hj.regions.entry (List.mem_append_left _ hrw)).1.1 hq hin

/-- **The jump table keeps its bytes** from the start to a state `d` of the fragment's memory (`FragSame`). -/
theorem jt_kept (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hj : TableInPlace proveCommitLoc jt cell S σ0 T pool wp sc msg m0) {d : MachineData}
    (hf : FragSame S σ0 pool wp T sc m0 d) {q : BitVec 64} (hq : InRange (jtR jt).1 (jtR jt).2 q) :
    d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨hP, hW, hR⟩ := jt_byte h hS hj hq
  have hos := (hj.regions.entry (List.mem_append_right _ (List.mem_singleton_self (jtR jt)))).1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have unm : ¬ (m0.dmem.get? q).isNone := fun hu ↦ by
    have := hP.2.1
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  have reg : ∀ {i}, i < T → ∀ {r}, r ∈ [(scratchCell (sc.tbs i) sc.off, scratchCellBytes), lineBlock (sc.lines i)] →
      ¬ InRange r.1 r.2 q := fun hi _ hr hin ↦
    hP.2.2 ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi, hr⟩, hin⟩
  refine hf q ?_
  rintro (hw | (hw | hw | hw | hw | (⟨i, hi, hw | hw⟩ | hw | hw)) | hw)
  · exact hW hw
  · have hsnw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
      have e := Fragment.sub_toNat hstk.1
      have h1 := hstk.1
      have h2 := hstk.2.1
      unfold NoWrap; rw [e]; omega
    exact not_both_of_apart hos.2 hos.1 hsnw hq (inRange_mono hw (Nat.le_add_right S 8))
  · exact hP.1 hw
  · exact unm hw
  · exact hR (.inl hw)
  · exact reg hi List.mem_cons_self hw
  · exact reg hi (List.mem_cons_of_mem _ List.mem_cons_self) hw
  · exact hP.1 hw
  · exact unm hw
  · exact unm hw

/-- **The jump table at the call**, its bytes at its label, off the callee's stack. -/
theorem jt_tablesAt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hj : TableInPlace proveCommitLoc jt cell S σ0 T pool wp sc msg m0) {d : MachineData}
    (hf : FragSame S σ0 pool wp T sc m0 d) (hk : Kept m0.dmem d.dmem) (hd : rspOf d = Fragment.fragBase m0) :
    ProverAsm.Statement.TablesAt d Sr [jt] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨⟨hb, hal⟩, hmap, hnw, hap⟩ := hj.bytes t ht
  refine ⟨⟨fun i hi ↦ ?_, hal⟩, fun i hi ↦ hk _ (hmap i hi), hnw, ?_⟩
  · rw [jt_kept h (by omega) hj hf (inRange_add _ hi)]
    exact hb i hi
  · exact (OffStack.callee h.2.2.2.1.1 hSr hd ⟨hnw, hap⟩).2

end

/-! ## The sink's `call` slot -/

/-- The sink's vtable's region. -/
abbrev sinkVt : BitVec 64 × Nat := (addrOf commitSinkVtableLabel, vtableCall + 8)

/-- The sink's `call` slot: the word at `vtableCall` in its vtable. -/
abbrev slotR : BitVec 64 × Nat := (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall, 8)

/-- `CommitPre`'s vtables: the sink's first, then `transform`'s. -/
theorem vt_cons : ProverAsm.Statement.vtableRegions
      (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) =
    sinkVt :: ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables transformVtables) := rfl

theorem sinkVt_roK : sinkVt ∈ roK := List.mem_append_left _ (List.mem_append_right _ (vt_cons ▸ List.mem_cons_self))

theorem sinkVt_rs {sc : Scratches} {m0 : MachineData} {msg : List K} : sinkVt ∈ rsK sc m0 msg :=
  rsK0_mem (roK_rs sinkVt_roK)

theorem sinkVt_noWrap (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    NoWrap sinkVt.1 sinkVt.2 := (commit_entry h sinkVt_rs).1.1

/-- The slot's bytes are the vtable's last. -/
theorem slotR_toNat (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    slotR.1.toNat = sinkVt.1.toNat + vtableCall := by
  have hnw := sinkVt_noWrap h
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by dsimp only at hnw ⊢; omega)

/-- A region apart from the sink's vtable is apart from its `call` slot. -/
theorem slotR_apart (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hap : Apart sinkVt.1 sinkVt.2 r.1 r.2) : Apart slotR.1 slotR.2 r.1 r.2 := by
  have e := slotR_toNat h
  unfold Apart at hap ⊢
  dsimp only at hap e ⊢
  omega

/-- A byte of the slot is one of the vtable's. -/
theorem slotR_sub (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : InRange slotR.1 slotR.2 q) : InRange sinkVt.1 sinkVt.2 q := by
  have hnw := sinkVt_noWrap h
  have e := slotR_toNat h
  unfold NoWrap at hnw
  dsimp only at hnw e
  rw [inRange_iff (by dsimp only; omega)] at hq
  rw [inRange_iff hnw]
  dsimp only at hq ⊢
  omega

/-- **The sink's `call` slot at the call**: a region of protected bytes. -/
theorem regItem_sinkSlot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0) :
    RegItem σ Sr d slotR := by
  obtain ⟨⟨hnw, hap⟩, -, hg⟩ := commit_entry h (sinkVt_rs (sc := sc) (m0 := m0) (msg := msg))
  have e := slotR_toNat h
  have hnw' : NoWrap slotR.1 slotR.2 := by
    unfold NoWrap at hnw ⊢
    dsimp only at hnw e ⊢
    omega
  exact regItem_prot h hSr hrt hd ⟨hnw', slotR_apart (r := (_, _)) h hap⟩ (GotApart.sub hg fun q hq ↦ slotR_sub h hq)
    fun q hq ↦ prot_sinkSlot h hq

/-! ## The call's regions -/

/-- The regions of `transform`'s arguments at the window over `buf` of `n` bytes, the table's buffers at `ev`, `tb`. -/
abbrev argRw (m0 : MachineData) (msg : List K) (buf : BitVec 64) (n : Nat) (ev tb : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(frameAt m0 480, 48), (frameAt m0 320, windowBytes), (buf, n), (frameAt m0 240, 32),
    (proveCommitLoc.msg m0, 8 * msg.length)] ++ nttRegions (frameAt m0 1712) ev tb (codeLogOf m0)

/-- The read-only regions at the call (`entryRo`): the sink's `call` slot, `transform`'s and the jump table `jt`. -/
abbrev roE (jt : Label × List UInt8) : List (BitVec 64 × Nat) :=
  slotR :: (roCall ++ ProverAsm.Statement.tableRegions [jt])

omit [Kraken.Labels] in
/-- **A region of the call's arguments**: a slot of the frame, the message, or a block handed out along the
fragment. -/
theorem argRw_cases {buf ev tb : BitVec 64} {n : Nat} {r : BitVec 64 × Nat} (hr : r ∈ argRw m0 msg buf n ev tb) :
    (∃ o k o' k', r = (frameAt m0 o, k) ∧ (o', k') ∈ frameOffs ∧ (o', k') ∈ slotsW ∧ o' ≤ o ∧ o + k ≤ o' + k' ∧
        o' + k' ≤ 2888 ∧ 0 < k ∧ 8 ≤ o) ∨
      r = (proveCommitLoc.msg m0, 8 * msg.length) ∨ r = (buf, n) ∨ r ∈ tableBlocks m0 ev tb := by
  simp only [argRw, nttRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨480, 48, 480, 328, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact .inl ⟨320, windowBytes, 320, 72, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  · exact .inr (.inr (.inl rfl))
  · exact .inl ⟨240, 32, 240, 40, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact .inr (.inl rfl)
  · exact .inl ⟨1712, nttBytes, 1712, 48, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  · exact .inr (.inr (.inr List.mem_cons_self))
  · exact .inr (.inr (.inr (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **The call's `RegionsRo` with the sink's `call` slot and the jump table** `jt` of a byte or more: from the call's
own (`call_regions`), the slot a word of the sink's vtable, the table in place (`TableInPlace`). -/
theorem callRo (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {jt : Label × List UInt8} (hj : TableInPlace proveCommitLoc jt cell S σ0 T pool wp sc msg m0)
    (hjp : 0 < jt.2.length) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {buf : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d) (hlb : OffLines T lines (buf, n)) (hn : 0 < n)
    {ev tb : BitVec 64}
    (hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d ∧ OffLines T lines r)
    (hpos : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2)
    (hR : RegionsRo σ d Sr (callRw sc m0 msg buf n ev tb) roCall) :
    RegionsRo σ d Sr (callRw sc m0 msg buf n ev tb) (roE jt) := by
  have hS : 8 ≤ S := by omega
  have hmem : jtR jt ∈ ProverAsm.Statement.tableRegions [jt] := List.mem_singleton_self _
  obtain ⟨hjos, -, hjg⟩ := hj.regions.entry (List.mem_append_right _ hmem)
  have hVt := regP_rs (sc := sc) (msg := msg) h hSr hrt hd sinkVt_rs
    ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (roK_ro sinkVt_roK)).1) (show 0 < vtableCall + 8 by decide)
  have hRF : ∀ r, r = (buf, n) ∨ r ∈ tableBlocks m0 ev tb → RegF σ0 σ T lines m0 Sr d r := by
    rintro r (rfl | hr)
    · exact regF_fresh h hSr hrt hd hfb hlb hn
    · exact regF_fresh h hSr hrt hd (hft r hr (hpos r hr)).1 (hft r hr (hpos r hr)).2 (hpos r hr)
  -- the vtable is apart from every writable region of the call
  have hsV : sinkVt ∈ roT := List.mem_append_left _ sinkVt_roK
  have hslot : ∀ r ∈ callRw sc m0 msg buf n ev tb, Apart sinkVt.1 sinkVt.2 r.1 r.2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_symm (apart_slot_rs (o' := 0) (n' := 8) h (by decide) (by decide) (by decide) (by decide)
        (by decide) sinkVt_rs hVt.2.1)
    rcases List.mem_append.mp hr with hr | hr
    · rcases argRw_cases hr with ⟨o, k, o', k', rfl, hm, -, h1, h2, h3, hk, -⟩ | rfl | hr
      · exact apart_symm (apart_slot_rs h hm h1 h2 h3 hk sinkVt_rs hVt.2.1)
      · exact (commit_ro h).cross hsV msg_rwK
      · exact apart_PF hVt (hRF r hr)
    · obtain rfl := List.mem_singleton.mp hr
      exact (commit_ro h).cross hsV it_rwK
  -- the table is apart from every writable region of the call
  have hJ : ∀ {r : BitVec 64 × Nat}, r ∈ rwK sc m0 msg → Apart (jtR jt).1 (jtR jt).2 r.1 r.2 :=
    fun hr ↦ hj.regions.cross hmem hr
  have hslJ : ∀ {o k o' k' : Nat}, (o', k') ∈ frameOffs → o' ≤ o → o + k ≤ o' + k' → o' + k' ≤ 2888 → 0 < k →
      Apart (jtR jt).1 (jtR jt).2 (frameAt m0 o) k := fun hm h1 h2 h3 hk ↦
    Fragment.apart_of_disjoint hjp hk hjos.1 (noWrap_slot h hk (by omega)) fun q hq hq' ↦
      hj.frame q (slot_loc h hm h1 h2 h3 hk hq') ⟨_, hmem, hq⟩
  have htab : ∀ r ∈ callRw sc m0 msg buf n ev tb, Apart (jtR jt).1 (jtR jt).2 r.1 r.2 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hslJ (o := 0) (k := 8) (o' := 0) (k' := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases List.mem_append.mp hr with hr | hr
    · rcases argRw_cases hr with ⟨o, k, o', k', rfl, hm, -, h1, h2, h3, hk, -⟩ | rfl | hr
      · exact hslJ hm h1 h2 h3 hk
      · exact hJ msg_rwK
      · have hf := hRF r hr
        exact Fragment.apart_of_disjoint hjp hf.2.1 hjos.1 hf.1.1.1 fun q hq hq' ↦
          (jt_byte h hS hj hq).1.not_fresh hf.2.2.1 hq'
    · obtain rfl := List.mem_singleton.mp hr
      exact hJ it_rwK
  have hall := (hR.insert (t := jtR jt) (regItem_prot h hSr hrt hd hjos hjg fun q hq ↦ (jt_byte h hS hj hq).1)
    htab).insert (t := slotR) (regItem_sinkSlot h hSr hrt hd) fun r hr ↦ slotR_apart h (hslot r hr)
  refine hall.mono (List.Sublist.refl _) fun t ht ↦ ?_
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_cons_self
  rcases List.mem_append.mp ht with ht | ht
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp ht)))


end

end

end ProverAsm.Commit.X64.Keep
