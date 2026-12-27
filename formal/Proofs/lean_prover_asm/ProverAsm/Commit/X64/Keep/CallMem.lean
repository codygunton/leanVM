module

public import ProverAsm.Commit.X64.Keep.CallOff
public import ProverAsm.Commit.X64.Keep.PoolOff
public import ProverAsm.Contract.Commit.CallerMem
import ProverAsm.Heavy

/-!
# `transform`'s clause on its caller's memory, at each call of `commit_keeping`

`call_mem` proves `CallerMem` at each call of `transform`, from the start's facts: `CommitPre`, `OodEntry` (for
`IN_TASK`) and the loaded image (`ImageSource`). The stack argument is the first word of `prove_execution`'s frame.
`IN_TASK`'s
byte and the read-only data are off all that the fragment writes, so they are as at the start (`offStart_same`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

public section

/-- A byte of a region off the GOT slots is off them. -/
theorem gotApart_byte [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) :
    GotApart q 1 := fun l hl i hi hx => h l hl i hi (by rw [BarFix.one hx]; exact hq)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {d : MachineData} {b w : Nat} {buf ev tb : BitVec 64}

/-- **A protected byte of the start at a call of `transform`**, off the call's stack, the GOT slots, the source's record
and the pool's bytes: the window's buffer is new, so the byte is not in it. -/
theorem callerByte_of (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (h8 : reg d .r8 = frameAt m0 240)
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    (hbuf : FreshK σ0 σ m0 (buf, 8 * winWords m0 b) d) {q : BitVec 64} (hP : Prot σ0 T sc m0 q) (hg : GotApart q 1)
    (hs : ¬ scratchRet d Sr q) (hf : ¬ InRange (frameAt m0 240) 32 q)
    (hu : ¬ PoolBytes σ T pool wp cell sc.tbs d.dmem q) :
    CallerByte Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf) d q where
  mapped := hP.mapped hk
  own := hP.not_own hrt
  got := hg
  stack := hs
  scr := hP.not_scratch hrt
  source := by rw [h8]; exact hf
  window := fun hx => hP.not_fresh hbuf hx
  pool := hu

/-- **What `transform` needs of its caller's memory** (`CallerMem`), at a call of `commit_keeping`. -/
theorem call_mem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hI : ImageSource S σ0 T cell sc m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0) (hSr : Sr + 8 ≤ S) (hd : rspOf d = Fragment.fragBase m0)
    (hdi : reg d .rdi = frameAt m0 480) (hsi : reg d .rsi = frameAt m0 1712) (h8 : reg d .r8 = frameAt m0 240)
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hfs : FragSame S σ0 pool wp T sc m0 d)
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    (hN : NttL σ0 m0 σ T lines (buf, 8 * winWords m0 b) ev tb d)
    (hbuf : FreshK σ0 σ m0 (buf, 8 * winWords m0 b) d) :
    CallerMem Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) d := by
  have hS : 8 ≤ S := by omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hin1 := ProverX64V3Clmul.Ntt.Transform.self_one (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  -- the stack argument is the first word of `prove_execution`'s frame
  have e0 : off (rspOf d) 8 = frameAt m0 0 := by
    rw [hd]
    exact (BitVec.sub_add_cancel _ _).trans (BitVec.add_zero _).symm
  have t0 : (frameAt m0 0).toNat = (rspOf m0).toNat := toNat_add_ofNat _ _ (by omega)
  have t240 : (frameAt m0 240).toNat = (rspOf m0).toNat + 240 := toNat_add_ofNat _ _ (by omega)
  have t480 : (frameAt m0 480).toNat = (rspOf m0).toNat + 480 := toNat_add_ofNat _ _ (by omega)
  -- a held region of `OodEntry` other than `IN_TASK`'s byte or the message
  obtain ⟨hPi, slot⟩ := inTask_start h ho hS
  have held : ∀ {r : BitVec 64 × Nat}, r ∈ Ood.Entry.heldR sc m0 msg → ∀ {q}, InRange r.1 r.2 q →
      CallerByte Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf) d q ∧
        d.dmem.get? q = m0.dmem.get? q := fun {r} hr {q} hq => by
    obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hr hq
    obtain ⟨h1, -, h3⟩ := Ood.Entry.reg_off hstk hS ho hr hq
    exact ⟨callerByte_of hrt h8 hk hbuf ⟨hoff.2.1, hsome, hoff.2.2.1⟩
      (gotApart_byte (ho.regs.entry (Ood.Entry.held_mem hr)).2.2 hq)
      (fun hx => h1 (entry_scratch hstk hSr hd hx)) (fun hx => h3 (hF.inFrag_slot (o := 240) (n := 32) (by decide) hx))
      fun hx => (ho.frame.sharedApart.2.2.2.1 _ (used_start hrt hx)).2.2.2 ⟨_, List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ hr)), hq⟩, offStart_same h hfs hsome hoff⟩
  -- an object of the image
  have image : ∀ {r : BitVec 64 × Nat}, RunOff S σ0 T sc m0 r → LinkOff r → Mapped m0.dmem r.1 r.2 →
      ∀ {q}, InRange r.1 r.2 q →
      CallerByte Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf) d q ∧
        d.dmem.get? q = m0.dmem.get? q := fun {r} hK hL hm {q} hq => by
    have hoff := hK.start h hq fun _ => hL.thread hq
    have hsome := BarFix.mapped hm hq
    exact ⟨callerByte_of hrt h8 hk hbuf ⟨hoff.2.1, hsome, hoff.2.2.1⟩ (gotApart_byte hL.got hq)
      (fun hx => hK.scratchRet h hq (entry_scratch hstk hSr hd hx))
      (fun hx => hoff.2.2.2.2 (hF.inFrag_slot (o := 240) (n := 32) (by decide) hx)) (image_poolOff h hK hL hrt hq),
      offStart_same h hfs hsome hoff⟩
  have hidx : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.oodRo :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
  have hidx' : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.heldR sc m0 msg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hidx)
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hL := hI.link
  have hR := hI.run
  have Sx := fun {q} hq => image hR.index hL.indexOff hL.index.1 (q := q) hq
  have hjm : Mapped m0.dmem (addrOf passTable) 16 := fun i hi => by
    obtain ⟨v, hv, -⟩ := hL.runJt.2 (i / 4) (show i / 4 < 4 by omega)
    have hb := hv.1 (i % 4) (Nat.mod_lt _ (by decide))
    rw [ProverAsm.Runtime.add_ofNat_add, show 4 * (i / 4) + i % 4 = i by omega] at hb
    exact hb
  have Jx := fun {q} hq => image hR.runJt hL.runJtOff hjm (q := q) hq
  refine {
    arg := fun q hq => ?_
    argSource := ?_
    argResult := ?_
    inTask := (held hmem hin1).1
    itArg := ?_
    itArgs := fun ev' tb' hN' => ?_
    itRo := fun hT hr => ?_
    ro := callerRo_cases ?_ ?_ ?_ fun v hv q hq => ?_
    inTaskIndex := ?_
    scratchIndex := ?_
    table := ⟨hL.runJt.1, fun i hi => ?_⟩
    record := ?_
    lanes := ?_
    msgNe := hmsg
    winNe := (hrt.1.2.1.2.2 _ hbuf.1).2.2.1
    dtpoff := hR.dtpoff
    cxa := hL.cxa }
  · -- the stack argument
    have hq' := hq
    rw [e0] at hq'
    have hfr := hF.inFrag_slot (o := 0) (n := 8) (by decide) hq'
    refine callerByte_of hrt h8 hk hbuf (prot_frame h hS hfr) (gotApart_byte hF.gotApart hfr)
      (call_stackArg h hSr hd hrt hq).2 (fun hx => ?_) fun hx => frame_not_reads h hfr (used_start hrt hx)
    rw [inRange_iff (by omega), t0] at hq'
    rw [inRange_iff (by omega), t240] at hx
    omega
  · rw [e0, h8]
    exact .inl (by omega)
  · rw [e0, hdi]
    exact .inl (by omega)
  · rw [e0]
    exact slot 0 8 (by decide)
  · -- `transform`'s arguments and tables
    rw [hsi] at hN' ⊢
    rw [hdi]
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN' hN.1
    have blk : ∀ r ∈ tableBlocks m0 ev' tb', ¬ InRange r.1 r.2 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
      fun r hr hx => hPi.not_fresh (hN.2 r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)).1 hx
    rintro ⟨r, hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact slot 480 48 (by decide) hx
        · exact slot 320 windowBytes (by decide) hx
        · exact hPi.not_fresh hbuf hx
        · exact slot 240 32 (by decide) hx
        · exact inTask_msg ho hx
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact slot 1712 nttBytes (by decide) hx
        · exact blk r hr hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (hR.inTask 2).tables t ht hx
  · exact oodRo_ne_one ((ho.frame.sharedApart.2.2.2.2.1 hT _ hr).2.2.2.2 (Ood.Entry.itR sc)
      (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)) hin1) rfl
  · -- `IN_TASK`'s `tls_index`
    refine fun q hq => ⟨(held hidx' hq).1, fun he => ?_⟩
    subst he
    have hap := ho.regs.2.2 _ hidx (Ood.Entry.itR sc)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact Fragment.not_apart (ho.regs.entry (Ood.Entry.held_mem hidx')).1.1
      (ho.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
      hq hin1 hap
  · exact fun q hq => ⟨(Sx hq).1, fun he => hR.inTaskIndex (he ▸ hq)⟩
  · exact fun q hq => ⟨(Jx hq).1, fun he => hR.inTaskRunJt (he ▸ hq)⟩
  · -- a vtable's `call` slot
    have hv' : v ∈ commitVtables ++ transformVtables := List.mem_append_right _ hv
    obtain ⟨h1, h2, h3, h4⟩ := vtable_start h hv' hq
    obtain ⟨-, r, hr, hrq⟩ := vtable_prot h hv' hq
    have hreg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r hr
    exact ⟨callerByte_of hrt h8 hk hbuf h2 (gotApart_byte hreg.2.2 hrq)
      (fun hx => h1 (entry_scratch hstk hSr hd hx)) (fun hx => h4 (Nat.lt_of_lt_of_le hx (by decide)))
      fun hx => h3 (used_start hrt hx), fun he => (hR.inTask 2).vtables (Nat.le_refl 2) v hv (he ▸ hq)⟩
  · obtain ⟨hw, -⟩ := ho.inTask
    refine ⟨fun i hi => (held hidx' (ProverAsm.Runtime.inRange_add hi)).1.mapped,
      (ho.regs.entry (Ood.Entry.held_mem hidx')).1.1, hw.of_agree fun i hi => ?_⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (held hidx' (ProverAsm.Runtime.inRange_add (by omega))).2
  · refine ⟨fun i hi => (Sx (ProverAsm.Runtime.inRange_add hi)).1.mapped, hL.index.2.1,
      hL.index.2.2.of_agree fun i hi => ?_⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (Sx (ProverAsm.Runtime.inRange_add (by omega))).2
  · have hi4 : i < 4 := hi
    obtain ⟨v, hv, he⟩ := hL.runJt.2 i hi
    refine ⟨v, hv.of_agree fun k hk4 => ?_, he⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (Jx (ProverAsm.Runtime.inRange_add (by omega))).2
  · exact frame_mapped h hS hk (o := 320) (n := windowBytes) (by decide)
  · exact Nat.le_trans (show rwOf m0 ≤ 64 from Nat.min_le_right _ _) (by decide)

end

end

#guard_axioms call_mem

end ProverAsm.Commit.X64.Keep
