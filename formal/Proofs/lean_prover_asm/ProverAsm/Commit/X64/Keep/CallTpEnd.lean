module

public import ProverAsm.Commit.X64.Keep.CallTpReturn
public import ProverAsm.Commit.X64.Keep.CallTpInline
public import ProverAsm.Commit.X64.Keep.InTaskImage
public import ProverX64V3Clmul.Ntt.Transform.TpTls
import ProverAsm.Heavy

/-!
# `transform`'s first call through its transpose

`first_call_transpose_end`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first
invocation one of two places:

- the end of the transpose's part (`Call.TpEnd`), on the inline path or the pool's: directive 439, the gathered passes'
  `__tls_get_addr` run, or directive 820 if the plan has no gathered pass. The record `Call.Late` holds there: the
  runtime, the pool ready, memory against the entry, and the output's tiles;
- directive 438 (`Call.AtTls`), on a plan whose first pass reads the lanes, with no transpose.

**The premises** beyond `first_call_transpose_inline`'s are the pool's contract `DrainSpecMachine` for a claim's stack
of `Sg` bytes, the bound `Sg + drainFrame + 624 ≤ Sr` and the claim's callees' room. `InTaskImage`
(`Keep/InTaskImage.lean`) holds the facts on the image, which `CommitPre` does not give: the two that
`first_call_transpose_inline` takes as `hvt` and `htab`, and that `IN_TASK`'s byte is not in the `call` slot of the
transpose's vtable.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

omit [Host] in
/-- The vtable of the transpose's job is part of the read-only data. -/
theorem tileVt_roK [Kraken.Labels] :
    ((addrOf transposeLaneMajorVtableLabel, vtableCall + 8) : BitVec 64 × Nat) ∈ roK := by
  have h1 : ((transposeLaneMajorVtableLabel, vtableCall + 8) : Label × Nat) ∈
      ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ ProverX64V3Clmul.Ntt.Transform.tlmVt_mem, rfl⟩
  have h2 : ((addrOf transposeLaneMajorVtableLabel, vtableCall + 8) : BitVec 64 × Nat) ∈
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) :=
    List.mem_map.mpr ⟨_, h1, rfl⟩
  exact List.mem_append_left _ (List.mem_append_right _ h2)

/-- **A byte of the read-only data at the start**: off the stack, protected, and none of the pool's bytes. -/
theorem roK_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hr : r ∈ roK) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet m0 S q ∧ Prot σ0 T sc m0 q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hrs := roK_rs (m0 := m0) (msg := msg) hr
  obtain ⟨-, -, hF, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, -, hSP, -, hRS, -⟩ := h
  obtain ⟨hos, -, -⟩ := hreg _ hrs
  obtain ⟨hmap, hsafe⟩ := hRS _ (roK_ro hr)
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hq
  refine ⟨Fragment.not_scratchRet_of_offStack hstk hos hq, ⟨?_, BarFix.mapped hmap hq, fun hx =>
    hSP q hx ⟨_, List.mem_append_left _ hrs, hq⟩⟩, fun hx => (hF.sharedApart.2.2.2.1 q hx).2.2.2
      ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hrs)), hq⟩⟩
  rw [e]
  exact (hsafe i hi).1

/-- **The premise of the transpose's dispatch at `transform`'s first entry**, given that `IN_TASK`'s byte is not in the
`call` slot of its vtable. -/
theorem first_tpShared (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hvp : 2 ≤ T → ¬ InRange (addrOf transposeLaneMajorVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (sc.tbs 0 + addrOf inTaskDtpoffLabel)) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).TpShared
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hbuf : ∃ σp dp, FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := by
    obtain ⟨σp, dp, hps⟩ := hs.1
    exact ⟨σp, dp, hps.2.2.2.2.2.2.1⟩
  obtain ⟨σp, dp, hbuf⟩ := hbuf
  have sub : ∀ q, InRange (addrOf transposeLaneMajorVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
      InRange (addrOf transposeLaneMajorVtableLabel) (vtableCall + 8) q := fun q hq =>
    BarFix.sub hq (by decide) (by decide)
  refine ⟨fun hT q hq => ?_, fun q hw hv => (roK_start h tileVt_roK (sub q hv)).2.1.not_fresh hbuf hw⟩
  obtain ⟨h1, h2, h3⟩ := roK_start h tileVt_roK (sub q hq)
  have used : ¬ PoolBytes σ T pool wp cell sc.tbs e.data.dmem q := fun hx => h3 (used_start hrt hx)
  refine ⟨h2.not_own hrt, fun hx => h1 (entry_scratch h.2.2.2.1.1 hSr hrsp hx), h2.not_scratch hrt, fun hx => ?_,
    fun he => hvp hT (by rw [← he]; exact hq), fun hx => used (.inl (.inl hx)), fun hx => ?_⟩
  · -- the source's record is a slot that the fragment writes
    have hx1 : InRange (reg e.data .r8) 32 q := hx
    rw [(first_args hs).2.2.1] at hx1
    refine slotW_not h hS (.inr tileVt_roK) (sub q hq) (.inr ?_)
    rw [slots_eq]
    exact ⟨(frameAt m0 240, 40), List.mem_map.mpr ⟨(240, 40), by decide, rfl⟩,
      Nat.lt_of_lt_of_le hx1 (show 32 ≤ 40 by decide)⟩
  · rcases hx with hx | ⟨i, -, hi, hx⟩
    · exact used (.inr (.inr ⟨hT, hx⟩))
    · exact used (.inr (.inl ⟨i, hi, .inr hx⟩))

/-- **`IN_TASK`'s `tls_index` in `transform`'s first invocation**: in place at its entry, not in the source's record,
and none of the bytes that may differ after the transpose. It is one of `OodEntry`'s held regions. -/
theorem first_inTaskTls (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (hc : ProverX64V3Clmul.Ntt.Transform.Pre
      (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).InTaskTls
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  have hro : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.oodRo :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
  have hmem : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.heldR sc m0 msg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hro)
  have hbuf : ∃ σp dp, FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := by
    obtain ⟨σp, dp, hps⟩ := hs.1
    exact ⟨σp, dp, hps.2.2.2.2.2.2.1⟩
  obtain ⟨σp, dp, hbuf⟩ := hbuf
  refine ⟨(first_inTask (d := e.data) h ho hSr hfr hs fun _ _ => rfl).1, fun q hq hx => ?_, fun q hq hx => ?_⟩
  · have hx : InRange (reg e.data .r8) 32 q := hx
    rw [(first_args hs).2.2.1] at hx
    exact (Ood.Entry.reg_off h.2.2.2.1.1 hS ho hmem hq).2.2
      (h.2.2.1.inFrag_slot (o := 240) (n := 32) (by decide) hx)
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hmem hq
  have hP : Prot σ0 T sc m0 q := ⟨hoff.2.1, hsome, hoff.2.2.1⟩
  obtain ⟨hst, -, hfg⟩ := Ood.Entry.reg_off h.2.2.2.1.1 hS ho hmem hq
  have stk : ¬ scratchRet e.data Sr q := fun hx => hst (entry_scratch h.2.2.2.1.1 hSr hrsp hx)
  have scr := hP.not_scratch hrt
  have used : ¬ PoolBytes σ T pool wp cell sc.tbs e.data.dmem q := fun hx =>
    (ho.frame.sharedApart.2.2.2.1 _ (used_start hrt hx)).2.2.2 ⟨_, List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)), hq⟩
  rcases hx with (hx | hx | hx) | hx | hx | (hx | hx | ⟨i, hi, hx⟩) | hx | ⟨hT, hx | (hx | ⟨i, -, hi, hx⟩) | hx⟩
  · exact stk (hc.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
  · -- the source's record is a slot of `prove_execution`'s frame
    have hx : InRange (reg e.data .r8) 8 q := hx
    rw [(first_args hs).2.2.1] at hx
    exact hfg (h.2.2.1.inFrag_slot (o := 240) (n := 8) (by decide) hx)
  · -- `IN_TASK`'s byte and the index are two of `OodEntry`'s regions
    have hap := ho.regs.2.2 _ hro (Ood.Entry.itR sc)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact Fragment.not_apart (ho.regs.entry (Ood.Entry.held_mem hmem)).1.1
      (ho.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
      hq hx hap
  · exact hP.not_fresh hbuf hx
  · exact stk hx
  · exact hP.not_own hrt hx
  · have hx : (e.data.dmem.get? q).isNone := hx
    rw [first_held h hS ho hs hmem hq] at hx
    exact ProverAsm.Runtime.not_none_of_some hsome hx
  · exact scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · exact scr hx
  · exact used (.inl (.inl ⟨hT, .inl hx⟩))
  · exact used (.inr (.inr ⟨hT, hx⟩))
  · exact used (.inr (.inl ⟨i, hi, .inr hx⟩))
  · obtain ⟨i, -, hi, hx⟩ := hx
    refine used (.inl (.inl ⟨hT, .inr (.inl ?_)⟩))
    have hPR : PoolReady σ T pool wp cell { sc with lines := lines } e.data.dmem := hc.pre.2.2.2.1
    have hnw : wp.toNat + 24 * T ≤ 2 ^ 64 :=
      (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
    have hx : InRange (wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
    have hi : i < T := hi
    rw [ProverX64V3Clmul.Ntt.Transform.po_in (by decide) (by omega)] at hx
    show InRange wp (24 * T) q
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega

end

section
variable [Host] {k kt kc kr ka kf : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **From `commit_keeping`'s start through the transpose of `transform`'s first invocation**: a stop; the end of the
transpose's part with the record (`Call.TpEnd`); or, with no transpose, the gathered passes' call at 438, before it
runs. -/
theorem first_call_transpose_end (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kc)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hI : ImageSource S σ0 T cell sc m0)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hit : InTaskImage T (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    {Sn Sd Sa Sc S' Sg : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S)
    (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hSc : Sc + 624 ≤ Sr)
    (hInl : S' + 856 ≤ Sr) (hcal : ProverX64V3Clmul.Ntt.Transpose.TlmCallees rt S' (sc.tbs 0))
    (hSg : Sg + drainFrame + 624 ≤ Sr) (hroom : rt.budget + 304 ≤ Sg) (hdr : DrainSpecMachine rt Sg cell sc.off)
    {tb : BitVec 64} {o : Nat} (hC : Contracts rt Sc tb cell o)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        (∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          (c.TpEnd kt (sc.tbs 0 + addrOf inTaskDtpoffLabel) s ∨ ∃ g, c.AtTls kt g s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hfr : 624 ≤ Sr := by omega
  refine (first_call_transpose_dispatch hp hpt h ho hcx hSn hnew hSd hstd hSa hmal hSr hSc hC hJR).bind fun s hs => ?_
  obtain ⟨-, hcell, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := hC
  have hcell0 : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := h.2.2.2.2.1.1.2.2.2.2.1
  have htb : tb = sc.tbs 0 := by
    have e : tb + addrOf workerIdDtpoffLabel = sc.tbs 0 + addrOf workerIdDtpoffLabel := hcell.symm.trans hcell0
    have := congrArg (fun x : BitVec 64 => x - addrOf workerIdDtpoffLabel) e
    simpa only [BitVec.add_sub_cancel] using this
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, hrest⟩ | hstop
  · have hsh := first_offShared h ho hSr hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl rfl rfl rfl rfl rfl rfl
    have hio := first_itOk h ho hSr hfr hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl
    have hsp := first_pubShared (Ss := Ss) h ho hSr hit.gathered hs hrt (j pin) (Jb pin) (H pin)
    have hst := first_tpShared (Ss := Ss) h hSr hit.transpose hs hrt (j pin) (Jb pin) (H pin)
    have hsi := first_inlShared h ho hSr hit.tables hs (hJR pin hs.1) σ lines
    have htl := first_scratchTls (Ss := Ss) h hI hSr hs hrt (j pin) (Jb pin) (H pin)
    have hco := first_callerOff (Ss := Ss) h ho hSr hs hrt (j pin) (Jb pin) (H pin)
    have hcp := first_callerPool (Sr := Sr) (Ss := Ss) h ho hs hrt (j pin) (Jb pin) (H pin)
    have hti := first_inTaskTls (Ss := Ss) h ho hSr hfr hs hrt (j pin) (Jb pin) (H pin) hc
    have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet e.data Sr q :=
      fun _ hq => first_stackArg h hSr hs.2.2.1 hrt hq
    have hstk : ProverX64V3Clmul.Ntt.Transpose.tlmStack S' + 624 ≤ Sr := by
      show 176 + 56 + S' + 624 ≤ Sr
      omega
    have he : sc.tbs 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := by rw [htb]
    rcases hrest with ⟨g, hA⟩ | ⟨g, hA⟩ | hrest
    · refine (ProverX64V3Clmul.Ntt.Transform.Call.InlT.toEnd hpt hpc hcal hc hio harg hSc hsh hsp hsi htl hco hcp hti
        hstk htls hplt he hA).mono fun s2 h2 => ?_
      exact h2.symm.imp_left fun h2 => ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl h2⟩
    · refine (ProverX64V3Clmul.Ntt.Transform.Call.PoolT.toEnd hpt hpc hpr hpa hpf hc hio harg hSc hsh hsp hst hsi htl
        hco hcp hti hSg hroom hdr htls hplt he hA).mono fun s2 h2 => ?_
      exact h2.symm.imp_left fun h2 => ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl h2⟩
    · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr hrest⟩)
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_tpShared
#guard_axioms first_inTaskTls
#guard_axioms first_call_transpose_end

end ProverAsm.Commit.X64.Keep
