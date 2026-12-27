module

public import ProverAsm.Commit.X64.Keep.CallEdges
public import ProverX64V3Clmul.Ntt.Transform.PoInline
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: from `commit_keeping`'s start to `drain`'s entry, or to the inline closure's

`first_call_drain`: `first_call_dispatch` with both paths run on.
- The pool's path: the thread alone, to the store that opens the dispatch (directive 648). There `DrainEntry` holds:
  every premise of the pool's contract at the sequential view of `drain`'s entry but the wait after the call, its stops
  and the job's `Safe`. `drain` is not run.
- The inline path: to the task closure's entry, with `JobPre` (`Call.InlEntry`). The closure is not run.

`first_pubShared` and `first_inlShared` give the two paths' premises on the caller's memory from `CommitPre`, `OodEntry`
and the entry's state. The window's record is a slot of `prove_execution`'s frame, all of it data memory.

**Two open inputs** remain, both on the dispatcher's `IN_TASK` byte: it is not in the `call` slot of the job's vtable
(`hvt`, with two threads or more), and in none of `transform`'s tables (`htab`). They say that the thread's block of
thread-local storage is apart from the image's read-only data. `OodEntry` says it of `ood_sample`'s data only.

**The stack**: a claim's `Sg` bytes, at least the runtime's callees' `Sc`, and `Sg + drainFrame + 624 ≤ Sr`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Kraken.Labels]

/-- No read-only region of `ood_sample` has one byte. -/
theorem oodRo_ne_one {r : BitVec 64 × Nat} (hr : r ∈ Ood.Entry.oodRo) : r.2 ≠ 1 := by
  have ht : ∀ t ∈ oodTables, t.2.length ≠ 1 := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        exact ht t h
      · obtain ⟨v, h, rfl⟩ := List.mem_map.mp hr
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
        exact show vtableCall + 8 ≠ 1 by decide
    · obtain rfl := List.mem_singleton.mp hr
      exact show ProverAsm.Statement.TranscriptTier.rcSize ≠ 1 by decide
  · unfold ProverAsm.Statement.tlsIndexRegions at hr
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
    exact show 16 ≠ 1 by decide

omit [Kraken.Labels] in
/-- Two addresses in one word are one. -/
theorem usize_addr {d : DataMem} {a x y : BitVec 64} (hx : UsizeAt d a x.toNat) (hy : UsizeAt d a y.toNat) : x = y := by
  have e := (ProverAsm.Bus.X64.word_of_usizeAt hx).symm.trans (ProverAsm.Bus.X64.word_of_usizeAt hy)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using e

omit [Kraken.Labels] in
/-- The table's header determines its buffers. -/
theorem nttAt_unique {d : DataMem} {a ev tb ev' tb' : BitVec 64} {N : Nat} (h : NttAt d a ev tb N)
    (h' : NttAt d a ev' tb' N) : ev = ev' ∧ tb = tb' := by
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := h'
  exact ⟨usize_addr h1 h1', usize_addr h2 h2'⟩

/-- The vtable of the gathered pass's job is part of the read-only data. -/
theorem runVt_roK : ((addrOf gatheredRunVtableLabel, vtableCall + 8) : BitVec 64 × Nat) ∈ roK := by
  have h1 : ((gatheredRunVtableLabel, vtableCall + 8) : Label × Nat) ∈
      ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ ProverX64V3Clmul.Ntt.Transform.run_mem, rfl⟩
  have h2 : ((addrOf gatheredRunVtableLabel, vtableCall + 8) : BitVec 64 × Nat) ∈
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) :=
    List.mem_map.mpr ⟨_, h1, rfl⟩
  exact List.mem_append_left _ (List.mem_append_right _ h2)

end

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **The `call` slot of the job's vtable at the start**: off the stack, protected, none of the pool's memory and of
what the pool's threads write. -/
theorem runVt_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : InRange (addrOf gatheredRunVtableLabel) (vtableCall + 8) q) :
    ¬ scratchRet m0 S q ∧ Prot σ0 T sc m0 q ∧ ¬ PoolMem pool wp T m0.dmem q ∧ ¬ WorkerMem σ0 wp T sc.tbs m0.dmem q ∧
      ¬ LateMem σ0 T sc.tbs q := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hr := runVt_roK
  have hrs := roK_rs (m0 := m0) (msg := msg) hr
  obtain ⟨-, -, hF, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, -, hSP, -, hRS, -⟩ := h
  obtain ⟨hos, -, -⟩ := hreg _ hrs
  obtain ⟨hmap, hsafe⟩ := hRS _ (roK_ro hr)
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hq
  have hw : ¬ WorkerMem σ0 wp T sc.tbs m0.dmem q := fun hx =>
    (hF.sharedApart.2.2.2.1 q (.inr hx)).2.2.2
      ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hrs)), hq⟩
  refine ⟨Fragment.not_scratchRet_of_offStack hstk hos hq, ⟨?_, BarFix.mapped hmap hq, fun hx =>
    hSP q hx ⟨_, List.mem_append_left _ hrs, hq⟩⟩, ?_, hw, fun hx => hw ?_⟩
  · rw [e]
    exact (hsafe i hi).1
  · rw [e]
    exact (hsafe i hi).2
  · rcases hx with hx | ⟨j, -, hj, hx⟩
    · exact .inr ⟨hT, hx⟩
    · exact .inl ⟨j, hj, .inr hx⟩

/-- **The premise of the publication at `transform`'s first entry**, given that `IN_TASK`'s byte is not in the `call`
slot of the job's vtable. -/
theorem first_pubShared (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S)
    (hvt : 2 ≤ T → ¬ InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (sc.tbs 0 + addrOf inTaskDtpoffLabel)) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).PubShared
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  refine ⟨h.2.2.1.scratch_callee_dispatch h.2.2.2.1 hSr hrsp hrt, fun hT hr => ?_, fun hT q hq => ?_⟩
  · have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
    exact oodRo_ne_one ((ho.frame.sharedApart.2.2.2.2.1 hT _ hr).2.2.2.2 (Ood.Entry.itR sc)
      (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)) (ProverX64V3Clmul.Ntt.Transform.self_one _)) rfl
  · have hin : InRange (addrOf gatheredRunVtableLabel) (vtableCall + 8) q := BarFix.sub hq (by decide) (by decide)
    obtain ⟨h1, h2, h3, h4, h5⟩ := runVt_start h hT hin
    refine ⟨h2.not_own hrt, fun hx => h1 (entry_scratch hstk hSr hrsp hx), h2.not_scratch hrt, fun hx => ?_,
      fun he => hvt hT (by rw [← he]; exact hq), fun hx => ?_, fun hx => h5 ?_⟩
    · -- the source's record is a slot that the fragment writes
      have hx1 : InRange (reg e.data .r8) 32 q := hx
      rw [(first_args hs).2.2.1] at hx1
      refine slotW_not h hS (.inr runVt_roK) hin (.inr ?_)
      rw [slots_eq]
      exact ⟨(frameAt m0 240, 40), List.mem_map.mpr ⟨(240, 40), by decide, rfl⟩,
        Nat.lt_of_lt_of_le hx1 (show 32 ≤ 40 by decide)⟩
    · rcases hrt.2.2.2.1 q hx with hx | ⟨i, h0, hi, hx⟩
      · exact h3 hx
      · exact h4 (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hx⟩⟩)
    · exact lateMem_same hrt.2.2.2.2.2.2.2 hx

/-- **`IN_TASK`'s byte at the start** is protected, and in no slot of `prove_execution`'s frame. -/
theorem first_it (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hS : 8 ≤ S) :
    Prot σ0 T sc m0 (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
      ∀ o n, o + n ≤ 2888 → ¬ InRange (frameAt m0 o) n (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hmem : Ood.Entry.itR sc ∈ Ood.Entry.heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hin : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    ProverX64V3Clmul.Ntt.Transform.self_one _
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hmem hin
  exact ⟨⟨hoff.2.1, hsome, hoff.2.2.1⟩, fun _ _ hon hq =>
    (Ood.Entry.reg_off h.2.2.2.1.1 hS ho hmem hin).2.2 (h.2.2.1.inFrag_slot hon hq)⟩

/-- `IN_TASK`'s byte is not in the message. -/
theorem first_it_msg (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) :
    ¬ InRange (proveCommitLoc.msg m0) (8 * msg.length) (sc.tbs 0 + addrOf inTaskDtpoffLabel) := fun hx => by
  have hap := (List.pairwise_cons.mp (List.pairwise_cons.mp ho.regs.1.2).2).1 (Ood.Entry.itR sc) List.mem_cons_self
  exact Fragment.not_apart
    (ho.regs.1.1 (Ood.Entry.msgR m0 msg) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    (ho.regs.1.1 (Ood.Entry.itR sc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1.1
    hx (ProverX64V3Clmul.Ntt.Transform.self_one _) hap

/-- **The table at `transform`'s first entry**: in its slot, its blocks handed out since the start. -/
theorem first_table (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (firstJ cx σ0 T sc lanes m0 msg pin)) :
    ∃ σ ev tb, NttAt e.data.dmem (frameAt m0 1712) ev tb (codeLogOf m0) ∧
      ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r e.data := by
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, -, hm⟩ := hs
  have hT := transform_pre h hSr (firstJ_frame hps) hJR hA hm
  clear hJR hA hm hps
  obtain ⟨σ, lines, ev, tb, h1⟩ := hT
  have hn := h1.2.1
  clear h1
  exact ⟨σ, ev, tb, hn.1, fun r hr h0 => (hn.2 r hr h0).1⟩

/-- The table's buffers at `transform`'s first entry hold no protected byte. -/
theorem first_table_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (firstJ cx σ0 T sc lanes m0 msg pin))
    {x : BitVec 64} (hP : Prot σ0 T sc m0 x) {ev tb : BitVec 64}
    (hN : NttAt e.data.dmem (frameAt m0 1712) ev tb (codeLogOf m0)) :
    ¬ InRange ev (8 * (nttEvals (codeLogOf m0)).length) x ∧ ¬ InRange tb (tableBytes * codeLogOf m0) x := by
  obtain ⟨σ, ev1, tb1, hN1, hb⟩ := first_table h hSr hs hJR
  obtain ⟨rfl, rfl⟩ := nttAt_unique hN hN1
  have block : ∀ r ∈ tableBlocks m0 ev tb, ¬ InRange r.1 r.2 x := fun r hr hx =>
    hP.not_fresh (hb r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)) hx
  exact ⟨block (ev, 8 * (nttEvals (codeLogOf m0)).length) List.mem_cons_self,
    block (tb, tableBytes * codeLogOf m0) (List.mem_cons_of_mem _ List.mem_cons_self)⟩

omit [Host] in
/-- **`InlShared` from its regions**, one by one, for a call `c` whose arguments are the given ones. -/
theorem inlShared_of [Kraken.Labels] {c : ProverX64V3Clmul.Ntt.Transform.Call} {x win w mp pn : BitVec 64} {n l N : Nat}
    {d : DataMem} (e1 : c.a.win = win) (e2 : c.a.w = w) (e3 : c.a.windowRows * c.a.numNtts = n)
    (e4 : c.a.msgPtr = mp) (e5 : c.a.msg.length = l) (e6 : reg c.m0 .rsi = pn) (e7 : c.a.N = N) (e8 : c.m0.dmem = d)
    (hmap : Mapped d win windowBytes) (hwin : ¬ InRange win windowBytes x) (hw : ¬ InRange w (8 * n) x)
    (hmsg : ¬ InRange mp (8 * l) x) (hn : ¬ InRange pn nttBytes x)
    (hb : ∀ ev tb, NttAt d pn ev tb N → ¬ InRange ev (8 * (nttEvals N).length) x ∧ ¬ InRange tb (tableBytes * N) x)
    (ht : ∀ t ∈ transformTables, ¬ InRange (addrOf t.1) t.2.length x) : c.InlShared x := by
  subst e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨fun ev tb hN q hq he => ?_, hmap⟩
  subst he
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨hev, htb⟩ := hb ev tb hN
  exact ProverX64V3Clmul.Ntt.Transform.Call.inRs_cases (P := fun r => ¬ InRange r.1 r.2 q) hwin hw hmsg hn hev htb ht
    r hr hx

/-- **The premise of the inline call at `transform`'s first entry**, given that `IN_TASK`'s byte is in none of
`transform`'s tables: the window's record and the table's header are slots of `prove_execution`'s frame, the window's
words and the table's buffers were handed out since the start, and `OodEntry` has the message apart from the byte. -/
theorem first_inlShared (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S)
    (htab : ∀ t ∈ transformTables, ¬ InRange (addrOf t.1) t.2.length (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (firstJ cx σ0 T sc lanes m0 msg pin))
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).InlShared
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hS : 8 ≤ S := by omega
  obtain ⟨hP, slot⟩ := first_it h ho hS
  have htb := fun ev tb hN => first_table_off (ev := ev) (tb := tb) h hSr hs hJR hP hN
  have hmsg := first_it_msg ho
  have hsi : reg e.data .rsi = frameAt m0 1712 := (first_args hs).2.1
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, -, hm⟩ := hs
  have hk1 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem e.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  have hbuf : FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := hps.2.2.2.2.2.2.1
  have hmap := frame_mapped h hS hk1 (o := 320) (n := windowBytes) (by decide)
  clear hA hm hps hJR hk1 h ho
  exact inlShared_of (n := winWords m0 pin.b) rfl rfl rfl rfl rfl hsi rfl rfl hmap
    (slot 320 windowBytes (by decide)) (fun hx => hP.not_fresh hbuf hx) hmsg (slot 1712 nttBytes (by decide)) htb htab

/-- **From `commit_keeping`'s start through `transform`'s first dispatch site**: under `first_call_dispatch`'s premises
and the two open inputs `hvt`, `htab`, a stop, or in `transform`'s first invocation: directive 196; the inline
closure's entry with its precondition (`Call.InlEntry`); or directive 648 on the pool's path, where the premises of the
pool's contract that `DrainEntry` lists hold at `drain`'s entry. -/
theorem first_call_drain (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hcx : KeepCtx cx T lanes m0 msg)
    (hvt : 2 ≤ T → ¬ InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (htab : ∀ t ∈ transformTables, ¬ InRange (addrOf t.1) t.2.length (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    {Sn Sd Sa Sc Sg : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S)
    (hstd : StandardSpec rt Sd) (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hcg : Sc ≤ Sg)
    (hSg : Sg + drainFrame + 624 ≤ Sr) {tb : BitVec 64} {o : Nat} (hC : Contracts rt Sc tb cell o)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          ((∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
              ProverX64V3Clmul.Ntt.Transform.c196 c.P196 g s) ∨
            c.InlEntry kt Sg s ∨
            (s.pc = Host.addrOf (kt + 648) ∧ ∃ σ1 d0,
              ProverX64V3Clmul.Ntt.Transform.DrainEntry ProverX64V3Clmul.Ntt.Transform.passSite c
                (sc.tbs 0 + addrOf inTaskDtpoffLabel) kt Sg c.sc.lines σ1 d0 s
                (c.poView ProverX64V3Clmul.Ntt.Transform.passSite kt Sg σ1.thr s.data)))) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hSc : Sc + 624 ≤ Sr := by omega
  have hSi : Sg + 624 ≤ Sr := by omega
  have hbud : rt.budget ≤ Sg := Nat.le_trans hC.1.1 hcg
  refine (first_call_dispatch hp hpt h ho hcx hSn hnew hSd hstd hSa hmal hSr hSc hC hJR).bind fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, -, hc, h196 | ⟨g, hA⟩ | ⟨g, hA⟩⟩ | hstop
  · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hc, .inl h196⟩)
  · have hsh := first_offShared h ho hSr hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl rfl rfl rfl rfl rfl rfl
    have hit := first_itOk h ho hSr (by omega) hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl
    have hsp := first_pubShared (Ss := Ss) h ho hSr hvt hs hrt (j pin) (Jb pin) (H pin)
    have hsi := first_inlShared h ho hSr htab hs (hJR pin hs.1) σ lines
    have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet e.data Sr q :=
      fun _ hq => first_stackArg h hSr hs.2.2.1 hrt hq
    refine (ProverX64V3Clmul.Ntt.Transform.Call.InlAt.jobPre hpt hc hit harg hSc hsh hsp hsi hSi hA).mono
      fun s2 h2 => ?_
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hc, .inr (.inl h2)⟩
  · have hsh := first_offShared h ho hSr hs hrt (c := firstInvocation rt Sr Ss σ T pool wp cell
      { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) rfl rfl rfl rfl rfl rfl rfl rfl
    have hsp := first_pubShared (Ss := Ss) h ho hSr hvt hs hrt (j pin) (Jb pin) (H pin)
    refine (ProverX64V3Clmul.Ntt.Transform.Call.PoolAt.to_drain hpt hc hSc hsh hsp hSg hbud hA).mono fun s2 h2 => ?_
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hc, .inr (.inr h2)⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_pubShared
#guard_axioms first_inlShared
#guard_axioms first_call_drain

end ProverAsm.Commit.X64.Keep
