module

public import ProverAsm.Bus.X64.Balance.Decompose.Facts
public import ProverAsm.Bus.X64.Balance.Forms.Bytes
public import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Whir.Rec.Kit.Kept

/-!
# `prove_balance`'s decomposition: the entry's runtime widened by its proof block

A `send` may free the entry's proof block, and a later allocation may hand its bytes out again, so the side's facts
count the blocks handed out since the entry from the runtime's memory at the entry, the unmapped memory and the
entry's proof block (`widen`). The proof block is the `ProverState`'s, so `BalancePre`'s `Regions` puts it off the
stack, apart from the stack arguments, the result, the GOT slots and the round constants, none of the runtime's and
none of the inputs (`pb_facts`); its bytes are outer memory (`psRegs_out`). So the entry's stack, the frame, the
inputs and the GOT slots are still none of those blocks' (`not_srcW`, `stack_srcW`), and what a call needs of the
runtime holds as before (`callee_rtPreW`, `rtAt_leafW`, `rt_call_eff_mixW`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (psSize rcSize PsHeap)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- The `ProverState`'s address, the eighth stack argument. -/
abbrev psOf (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 8)

/-- The entry's regions, the stack arguments and the result first. -/
theorem pre_regs' (h : BalanceInputs rt S σ0 a m0) :
    Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: (a.ps.regions (psOf m0) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])) := by
  simpa [preRs, List.append_assoc] using h.regions

/-- **A region of the `ProverState`'s at the entry**: off the stack, none of the runtime's, apart from the GOT
slots, the stack arguments, the result and the round constants. -/
theorem psRegs_facts (h : BalanceInputs rt S σ0 a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.ps.regions (psOf m0)) :
    OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ0.own (off x.1 i)) ∧ GotApart x.1 x.2 ∧
      Apart (off (rspOf m0) 8) 64 x.1 x.2 ∧ Apart (reg m0 .rdi) 120 x.1 x.2 ∧ Apart x.1 x.2 ProverAsm.Statement.TranscriptTier.rcAddr rcSize := by
  have hr := pre_regs' h
  have hin : x ∈ a.ps.regions (psOf m0) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)] :=
    List.mem_append_left _ hx
  obtain ⟨h1, h2, h3⟩ := hr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
  exact ⟨h1, h2, h3, (List.pairwise_cons.mp hr.2).1 _ (List.mem_cons_of_mem _ hin),
    (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).1 _ hin,
    (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).2).2.2 _ hx _
      List.mem_cons_self⟩

/-- **The `ProverState`'s facts at the entry**: off the stack, none of the runtime's, apart from the GOT slots, the
stack arguments, the result and the round constants. -/
theorem ps_facts (h : BalanceInputs rt S σ0 a m0) :
    OffStack m0 S (psOf m0) psSize ∧ (∀ i < psSize, ¬σ0.own (off (psOf m0) i)) ∧ GotApart (psOf m0) psSize ∧
      Apart (off (rspOf m0) 8) 64 (psOf m0) psSize ∧ Apart (reg m0 .rdi) 120 (psOf m0) psSize ∧
      Apart (psOf m0) psSize ProverAsm.Statement.TranscriptTier.rcAddr rcSize :=
  psRegs_facts h List.mem_cons_self

/-- **A byte of a region of the `ProverState`'s is outer memory**: the transcript's, none of the start's regions. -/
theorem psRegs_out (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {x : BitVec 64 × Nat}
    (hx : x ∈ a.ps.regions (psOf m0)) {i : Nat} (hi : i < x.2) :
    Quiet σ0 S a m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, -, hgot, hargs, hres, -⟩ := psRegs_facts h hx
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h.toBalanceEntry).1.1
  have h72 := (pre_frame h.toBalanceEntry).2.2.2.1
  have hfz : fsz = 2464 := rfl
  have hnw := hoff.1
  have hstk := hoff.2
  unfold NoWrap at hnw
  unfold Apart at hstk hargs hres
  rw [toNat_sub_ofNat hS0] at hstk
  have hargs8 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  rw [hargs8] at hargs
  have hp : (x.1 + BitVec.ofNat 64 i).toNat = x.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine .inr (.inr ⟨.inr ⟨_, hx, inRange_off hi⟩, fun ⟨y, hy, hq⟩ => ?_⟩)
  simp only [startRegions, List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | rfl | ⟨l, hl, rfl⟩ <;> dsimp only at hq
  · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), hp] at hq
    omega
  · have hnwR := ((pre_frame h.toBalanceEntry).2.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    unfold NoWrap at hnwR
    rw [inRange_iff hnwR, hp] at hq
    dsimp only at hnwR hq
    omega
  · have hgl := (pre_got h.toBalanceEntry).1.1 l hl
    obtain ⟨-, hnwg, -, -⟩ := hgl
    unfold NoWrap at hnwg
    rw [inRange_iff hnwg] at hq
    obtain ⟨t, ht, he⟩ := addr_of_range hq.1 hq.2
    refine hgot l (List.Sublist.subset (by decide) hl) t ht ?_
    rw [← he]
    exact inRange_off hi

/-- **The `ProverState`'s bytes are outer memory**: the transcript's, none of the start's regions. -/
theorem ps_out (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {i : Nat} (hi : i < psSize) :
    Quiet σ0 S a m0 (psOf m0 + BitVec.ofNat 64 i) :=
  psRegs_out h hS (x := (psOf m0, psSize)) List.mem_cons_self hi

omit [Kraken.Labels] in
/-- The entry's proof block is a region of the `ProverState`'s. -/
theorem pb_mem {x : BitVec 64 × Nat} (hx : x ∈ a.ps.proofBlock) : x ∈ a.ps.regions (psOf m0) := by
  simp only [PsArgs.regions, PsHeap.blocks, List.mem_cons, List.mem_append]
  exact .inr (.inl (.inl hx))

/-- **A byte of the entry's proof block**: data memory then, none of the runtime's, off the entry's stack, none of
the inputs, the `ProverState`'s or the GOT slots'. -/
theorem pb_facts (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64}
    (hp : InRegions a.ps.proofBlock p) :
    (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬scratchRet m0 S p ∧ ¬a.inputs p ∧
      ¬InRange (psOf m0) psSize p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p := by
  obtain ⟨x, hx, hin⟩ := hp
  obtain ⟨hoff, hown, hgot, -, -, -⟩ := psRegs_facts h (pb_mem (m0 := m0) hx)
  have hps := h.ps
  have hlv := hps.1.2.1.2.1 x hx
  have hnw := hoff.1
  have he : p = x.1 + BitVec.ofNat 64 (p - x.1).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h.toBalanceEntry).1.1
  have h72 := (pre_frame h.toBalanceEntry).2.2.2.1
  refine ⟨by rw [he]; exact hlv.2.1 _ hin, by rw [he]; exact hown _ hin, fun hs => ?_, fun hi => ?_, fun hq => ?_,
    fun l hl i hi hq => hgot l hl i hi (by rw [hq]; exact hin)⟩
  · refine not_inRange_of_apart (b := rspOf m0 - BitVec.ofNat 64 S) (n := S + 8) hoff.2.symm
      (by unfold NoWrap; rw [toNat_sub_ofNat hS0]; omega) hnw hin hs
  · obtain ⟨hreg, -⟩ := pre_input h hi
    exact hreg ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pb_mem hx)), hin⟩
  · have hdis := hps.1.2.2.2.2.2.2
    have hap := (List.pairwise_cons.mp hdis.2).1 x (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hx))
    exact not_inRange_of_apart hap (hdis.1 _ List.mem_cons_self) hnw hin hq

/-- **A byte of the entry's proof block is outer memory.** -/
theorem pb_out (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {p : BitVec 64}
    (hp : InRegions a.ps.proofBlock p) : Quiet σ0 S a m0 p := by
  obtain ⟨x, hx, hin⟩ := hp
  have he : p = x.1 + BitVec.ofNat 64 (p - x.1).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [he]
  exact psRegs_out h hS (pb_mem hx) hin

/-- **A byte of the function's result**: data memory at the entry, none of the runtime's, off the stack and not of the entry's proof block. -/
theorem result_facts (h : BalanceInputs rt S σ0 a m0) {q : BitVec 64} (hq : InRange (reg m0 .rdi) 120 q) :
    (m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ ¬scratchRet m0 S q ∧ ¬InRegions a.ps.proofBlock q := by
  have hr := pre_regs' h
  obtain ⟨hoff, hown, -⟩ := hr.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h.toBalanceEntry).1.1
  have h72 := (pre_frame h.toBalanceEntry).2.2.2.1
  have he : q = reg m0 .rdi + BitVec.ofNat 64 (q - reg m0 .rdi).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨by rw [he]; exact h.result _ hq, by rw [he]; exact hown _ hq, fun hs => ?_, fun ⟨x, hx, hin⟩ => ?_⟩
  · exact not_inRange_of_apart (b := rspOf m0 - BitVec.ofNat 64 S) (n := S + 8) hoff.2.symm
      (by unfold NoWrap; rw [toNat_sub_ofNat hS0]; omega) hoff.1 hq hs
  · obtain ⟨hx0, -, -, -, hap, -⟩ := psRegs_facts h (pb_mem (m0 := m0) hx)
    exact not_inRange_of_apart hap hoff.1 hx0.1 hin hq

/-- **A block live at the entry, but the proof's, is none of those handed out since**: these are the runtime's, not in use or the proof block's. -/
theorem Since.old (h : BalanceInputs rt S σ0 a m0) {σ : RtState} {d : MachineData} {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hpb : b ∉ a.ps.proofBlock)
    (hn : NewBlk (widen a σ0) m0 σ d b.1 b.2) : False := by
  have hla := (pre_rt h.toBalanceEntry).2.2.1
  have hm := (hla.2.2 b hb).1
  have hpos := (hla.2.2 b hb).2.2.2.2.1
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_off hpos
  rcases (hn.2.2 0 hpos).1 with (ho | ⟨x, hx, hq⟩) | hu
  · exact hla.1 b hb 0 hpos ho
  · refine hpb (ProverAsm.Whir.Rec.Kit.live_eq hla hb (ProverAsm.Transcript.X64Tier.ProverStateAt.live h.ps.1 x ?_) hin hq ▸ hx)
    simp only [PsHeap.blocks, List.mem_append]
    exact .inl (.inl hx)
  · have := hm 0 hpos
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **The `ProverState` is none of the entry's proof block.** -/
theorem ps_pb (h : BalanceInputs rt S σ0 a m0) {t : Nat} (ht : t < psSize) :
    ¬InRegions a.ps.proofBlock (psOf m0 + BitVec.ofNat 64 t) := fun hp =>
  (pb_facts h hp).2.2.2.2.1 (inRange_off ht)

/-- **The frame is none of the entry's proof block.** -/
theorem frame_pb (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {i : Nat} (hi : i < fsz + 72) :
    ¬InRegions a.ps.proofBlock (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := fun hp =>
  (frame_entry h.toBalanceEntry hS hi).2.2 0 0 0 _ (pb_out h hS hp)

omit [Kraken.Labels] in
/-- **A byte of the entry's data memory, none of the runtime's then and not of its proof block**, is not where the
blocks come from. -/
theorem not_srcW {p : BitVec 64} (hm : (m0.dmem.get? p).isSome) (hn : ¬σ0.own p)
    (hpb : ¬InRegions a.ps.proofBlock p) : ¬((widen a σ0).own p ∨ Unm m0 p) :=
  fun hc => hc.elim (fun ho => ho.elim hn hpb) fun hu => not_src hm hn (.inr hu)

/-- Such a byte is none of the runtime's at `σ`. -/
theorem entry_not_ownW {σ : RtState} {d : MachineData} (hrt : RtAt rt (widen a σ0) m0 σ d) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (hn : ¬σ0.own p) (hpb : ¬InRegions a.ps.proofBlock p) : ¬σ.own p :=
  fun ho => not_srcW hm hn hpb (hrt.2.2 p ho)

/-- The entry's stack is none of the entry's proof block. -/
theorem stack_pb (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64} (hs : scratchRet m0 S p) :
    ¬InRegions a.ps.proofBlock p := fun hp => (pb_facts h hp).2.2.1 hs

/-- **A byte of the entry's stack is not where the blocks come from.** -/
theorem stack_srcW (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64} (hs : scratchRet m0 S p) :
    ¬((widen a σ0).own p ∨ Unm m0 p) :=
  not_srcW (stack_entry h hs).1 (stack_entry h hs).2 (stack_pb h hs)

/-- **An input byte is not where the blocks come from.** -/
theorem input_srcW (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬((widen a σ0).own p ∨ Unm m0 p) :=
  not_srcW (input_facts h hp).2.2 (input_facts h hp).1 fun hb => (pb_facts h hb).2.2.2.1 hp

/-- **A byte of the result is not where the blocks come from.** -/
theorem result_srcW (h : BalanceInputs rt S σ0 a m0) {q : BitVec 64} (hq : InRange (reg m0 .rdi) 120 q) :
    ¬((widen a σ0).own q ∨ Unm m0 q) :=
  let ⟨h1, h2, _, h4⟩ := result_facts h hq
  not_srcW h1 h2 h4

/-- **A byte of a GOT slot is not where the blocks come from.** -/
theorem got_srcW (h : BalanceInputs rt S σ0 a m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬((widen a σ0).own (gotAddr l + BitVec.ofNat 64 i) ∨ Unm m0 (gotAddr l + BitVec.ofNat 64 i)) := by
  obtain ⟨hw8, -, hno⟩ := (pre_rt h.toBalanceEntry).2.2.2.2.1.1 l hl
  have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by
    rw [WordAt.get? hw8 hi]; rfl
  exact not_srcW hm8 (hno i hi) fun hb => (pb_facts h hb).2.2.2.2.2 l hl i hi rfl

/-- **A block handed out since the entry, counted from the widened entry**: each byte outer memory or not data
memory at the entry. -/
theorem newW_out (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk (widen a σ0) m0 σ1 d b n) :
    ∀ i < n, Quiet σ0 S a m0 (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := fun i hi =>
  (hb.2.2 i hi).1.imp_left fun ho => ho.elim .inl (pb_out h hS)

/-- **A block handed out since the entry is apart from the start's regions**, counted from the widened entry. -/
theorem new_apartW (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk (widen a σ0) m0 σ1 d b n) (hn : 0 < n) {r : Nat} {b2 : BitVec 64}
    {n2 : Nat} (hr : (startRegions m0)[r]? = some (b2, n2)) : Apart b n b2 n2 := by
  have hx := (start_facts h.toBalanceEntry hS).1 _ (List.mem_of_getElem? hr)
  have hn2 := start_pos (List.mem_of_getElem? hr)
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases newW_out h hS hb i hi with ho | hu
  · rw [hj'] at ho
    exact (hx.2.2 j hj).2 0 0 0 _ ho
  · rw [hj'] at hu
    have := hx.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **A callee's runtime precondition**, entered `fsz` bytes below the entry's RSP with `Sr` bytes of stack, the
runtime counted from the widened entry. -/
theorem callee_rtPreW (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel (widen a σ0).own) m0.dmem d.dmem)
    (hrt : RtAt rt (widen a σ0) m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hpre := pre_rt h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun p hp ho => ?_, hrt.got, fun l hl i hi hs => hpre.2.2.2.2.2 l hl i hi (callee_stack h.toBalanceEntry hSr hd hs).1⟩
  · obtain ⟨j, hj⟩ : ∃ j, j = S - fsz - Sr + i := ⟨_, rfl⟩
    have hin : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j) := by
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
        toNat_sub_ofNat hS0]
      omega
    have := hk.getRt (fun ho => stack_srcW h hin (.inl ho)) (stack_entry h hin).1
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), hf]; omega), toNat_sub_ofNat (by omega), hf]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack h.toBalanceEntry hSr hd hp
    exact stack_srcW h hs (hrt.2.2 p ho)

end

section
variable [Host] {k : Nat} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin}
  {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The runtime across a leaf that writes only the frame below the return address**, counted from the widened
entry. -/
theorem rtAt_leafW {rt : Runtime} (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel (widen a σ0).own)) (h0 : c.rs[0]? = some (17, fsz + 72)) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    {σ : RtState} (hrt : RtAt rt (widen a σ0) m0 σ st.data) : RtAt rt (widen a σ0) m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun p hp ho => by
      obtain ⟨hs, hm0, hn⟩ := frame_lim h.toBalanceEntry hS hA h0 hp
      exact entry_not_ownW hrt hm0 hn (stack_pb h hs) ho)
    fun l hl i hi hp => (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl i hi (frame_lim h.toBalanceEntry hS hA h0 hp).1

/-- **A call into the runtime from a cut whose gift is partly outside the cut's regions**, the runtime counted from
the widened entry: `rt_call_eff_mix`, the gift's part `Gx` outside the cut's regions outer memory or not data memory
at the entry; the bytes `Gr` that the call may release are among them. -/
theorem rt_call_eff_out {rt : Runtime} {Sr : Nat} (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel (widen a σ0).own))
    (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 : MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt (widen a σ0) m0 σ st1.data) {G Gx : BitVec 64 → Prop} {d2 : MachineData}
    {Gr : BitVec 64 → Prop} (hpost : RtPostGive rt Sr σ σ' G Gr st1.data d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ p, G p → InLim (c.envAt k g st.data) clim p ∨ Gx p)
    (hGx : ∀ p, Gx p → Quiet σ0 S a m0 p ∨ Unm m0 p) (hGr' : ∀ p, Gr p → Gx p ∧ ((widen a σ0).own p ∨ Unm m0 p))
    (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Gx (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Quiet σ0 S a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ Gx q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel (widen a σ0).own) := by
  have hS : fsz ≤ S := by omega
  have hk0 : KeptRel (rtRel (widen a σ0).own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hsrc : ∀ q, (widen a σ0).own q ∨ Unm m0 q → Quiet σ0 S a m0 q ∨ Unm m0 q := fun q hq =>
    hq.imp_left fun ho => ho.elim .inl (pb_out h hS)
  refine CallEff.of_rt_give hpost hk0 hrt.2.2 (fun q hq => hsrc q (.inl hq))
    (fun q hq => .inl (callee_out h.toBalanceEntry hSr hd hq)) hG hGx hGr'
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi hc => ?_
  obtain ⟨hno, hst⟩ := hreg r b n hr i hi
  rcases hc with hc | hc | hc
  · exact hno hc
  · obtain ⟨hs, hlt⟩ := scratch_below h.toBalanceEntry hSr hd hc
    rcases hst with rfl | hst
    · rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs
  · exact hGr r b n hr i hi hc

/-- `rt_call_eff_out`, the gift's part `Gx` outside the cut's regions where the blocks come from. -/
theorem rt_call_eff_mixW {rt : Runtime} {Sr : Nat} (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel (widen a σ0).own))
    (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 : MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt (widen a σ0) m0 σ st1.data) {G Gx : BitVec 64 → Prop} {d2 : MachineData}
    {Gr : BitVec 64 → Prop} (hpost : RtPostGive rt Sr σ σ' G Gr st1.data d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ p, G p → InLim (c.envAt k g st.data) clim p ∨ Gx p)
    (hGx : ∀ p, Gx p → (widen a σ0).own p ∨ Unm m0 p) (hGr' : ∀ p, Gr p → Gx p)
    (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Gx (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Quiet σ0 S a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ Gx q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel (widen a σ0).own) :=
  rt_call_eff_out h hSr hA h0 hd hk1 hrt hpost hG
    (fun q hq => (hGx q hq).imp_left fun ho => ho.elim .inl (pb_out h (by omega))) (fun q hq => ⟨hGr' q hq, hGx q (hGr' q hq)⟩) hGr hreg

end

end

end ProverAsm.Bus.X64.Balance.Decompose
