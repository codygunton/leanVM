module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.CopyXor
public import ProverX64V3Clmul.Trace.Append.Body.Resized

/-!
# The `XOR` table's chunks' pointers, from the resize to the job (x86-64)

`append_copy`: from `AtResized`, the end of the `XOR` table's resize, `RowSet::append` reaches `AtCopied`: the job, `.LBB507_40`
(directive 195 of `xorRsz`), with the chunks' pointers in `dst`. With a chunk it allocates `dst` and copies them; with none it is at
the job already, and `dst` is empty, RAX the dangling pointer `8`. Or `dst`'s allocation fails, and it reaches a stop entry.

From the job on, the code stores the job's words in the frame, then calls `__tls_get_addr`. That is not here.

R12. The copy gives no value to R12 and needs none: neither `AtResized` nor `AtCopied` speaks of it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **`dst` at the job**: with a chunk, a live block of `8 C` bytes at `dp`; none of its bytes in the chunks' buffer `hc`, in one
of the `C` chunks `cp`, or, but for the old buffer's, in a block that was live at the resize's start `X`; the word at `8 c` the
pointer of chunk `c`. With no chunk, nothing. -/
structure DstOk (X : RCtx) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (d : DataMem) : Prop where
  live : 0 < chunksOf X.E → (dp, 8 * chunksOf X.E) ∈ σ.live
  off : ∀ q, InRange dp (8 * chunksOf X.E) q → ¬ InRegions (hc.block 24) q ∧
    ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)
  noChunk : ∀ q, InRange dp (8 * chunksOf X.E) q → ∀ c < chunksOf X.E, ¬ InRange (cp c) X.cb q
  fresh : ∀ q, InRange dp (8 * chunksOf X.E) q → X.Fresh q
  copied : ∀ c < chunksOf X.E, WordAt d (dp + BitVec.ofNat 64 (8 * c)) 8 (cp c).toNat

end

section
variable [Host]

/-- **The `XOR` table's job's inputs in place**, for the caller's values `C` at `RowSet::append`'s entry `m`, the function placed at
`K0`: the machine at the job (`pc`), RAX `dst` `dp`, R13 the chunks' count. `start` to `saved` are `Resized`'s, for the runtime's
state `σ` and the machine's own memory HERE: the tasks' loop's end (`σT`, `dT`), what the resize and the copy kept of it
(`AState`, so `KeptOff` and the same threads), the frame's words, the tasks and their live block, the saved registers. `dst` is
`DstOk`. -/
structure Copied (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (dS : DataMem) (σT : RtState) (hv : VecHdr)
    (dT : DataMem) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (st : MachineState) : Prop where
  start : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)
  loop : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv dT
  rsz : AState rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) σ hc cp (chunksOf (rszCtx C m σT dT).E)
    (chunksOf (rszCtx C m σT dT).E) st.data.dmem
  dst : DstOk (rszCtx C m σT dT) σ hc cp dp st.data.dmem
  frame : TFrame .xor (C.Q .xor) C.F (tls0 C.F m) C.sf hv ((C.Q .xor).idx (C.Q .xor).P 0) (rszCtx C m σT dT).E st.data
  tasks : DoneAt st.data.dmem hv.ptr (C.Q .xor) (C.start .xor) (C.Q .xor).P 0
  tlive : BlocksLive σ st.data.dmem (hv.block 32)
  saved : PSaved C.F m st.data.dmem
  pc : st.pc = Host.addrOf (K0 + b11Offset + 195)
  rax : reg st.data .rax = dp
  r13 : reg st.data .r13 = BitVec.ofNat 64 (chunksOf (rszCtx C m σT dT).E)

/-- **The `XOR` table's job's inputs in place** (`Copied`), for some values of the run. -/
def AtCopied (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp, Copied K0 rt S C m dS σT hv dT σ hc cp dp st

end

end

public section

/-! ## `dst` -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx} {σ : RtState} {hc : VecHdr}
  {cp : Nat → BitVec 64} {dp : BitVec 64} {d : DataMem}

/-- `dst`, its pointers copied. -/
theorem CState.dstOk' (h : CState rt S m0 K X σ hc cp dp (chunksOf X.E) d) : DstOk X σ hc cp dp d :=
  ⟨fun _ ↦ h.dst, h.dstOk, h.dstNew, fun _ ↦ h.dstFresh, h.copied⟩

omit [Kraken.Labels] in
/-- With no chunk, `dst` is empty. -/
theorem DstOk.none (h0 : chunksOf X.E = 0) : DstOk X σ hc cp dp d := by
  have hn : ∀ q, ¬ InRange dp (8 * chunksOf X.E) q := fun q hq ↦ by
    unfold InRange at hq
    omega
  exact ⟨fun h ↦ absurd h (by omega), fun q hq ↦ absurd hq (hn q), fun q hq ↦ absurd hq (hn q), fun q hq ↦ absurd hq (hn q),
    fun c hc ↦ absurd hc (by omega)⟩

end

/-! ## What the loop's end left is still there -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData} {dS dT : DataMem} {σT σ σ' : RtState}
  {hv hc hc' : VecHdr} {cp cp' : Nat → BitVec 64} {dp : BitVec 64} {st st' : MachineState}

/-- **What the resize's end has besides the table is still there in a later state of the same resize** (`AState` from the same
start, `C` chunks): each such byte is as at the start in both. -/
theorem Resized.toCopied (r : Resized K0 rt S C m dS σT hv dT σ hc cp st) (h : AppendCallPre rt S Sw Sd C m)
    (a : AState rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) σ' hc' cp' (chunksOf (rszCtx C m σT dT).E)
      (chunksOf (rszCtx C m σT dT).E) st'.data.dmem)
    (hd : DstOk (rszCtx C m σT dT) σ' hc' cp' dp st'.data.dmem) (hrsp : reg st'.data .rsp = C.F) (hdf : st'.data.df = false)
    (hpc : st'.pc = Host.addrOf (K0 + b11Offset + 195)) (hrax : reg st'.data .rax = dp)
    (hr13 : reg st'.data .r13 = BitVec.ofNat 64 (chunksOf (rszCtx C m σT dT).E)) :
    Copied K0 rt S C m dS σT hv dT σ' hc' cp' dp st' := by
  have hF : FrameFit S C.F := h.frameFit
  have hl := r.loop
  have hfr := r.frame
  have word : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v → WordAt st'.data.dmem (slot C.F o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦
      have hq := slot_inRange (F := C.F) (o := _) (i := i) (by omega) hF.hi
      (a.frame _ hq).trans (r.rsz.frame _ hq).symm
  -- The tasks' block is the loop's own, so no byte of it is in the old chunks' buffer.
  have notOld : ∀ q, InRegions (hv.block 32) q → ¬ InRegions ((C.hc0 .xor).block 24) q := fun q hq ⟨b, hb, hin⟩ ↦ by
    have hk := h.live_ok (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
    exact (hl.freshT q hq).elim hk.2.1 (isSome_not_isNone hk.2.2)
  have task : ∀ q, InRegions (hv.block 32) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    have hq' := inLive_of_block hl.live hq
    (a.fixed q hq' (notOld q hq)).2.2.trans (r.rsz.fixed q hq' (notOld q hq)).2.2.symm
  refine ⟨r.start, hl, a, hd, ⟨hrsp, hdf, word (by omega) hfr.cap, word (by omega) hfr.ptr, word (by omega) hfr.wn,
    word (by omega) hfr.wend, word (by omega) hfr.last, word (by omega) hfr.wtls, word (by omega) hfr.wsf, hfr.le,
    fun hk ↦ word (by omega) (hfr.wpp hk), word (by omega) hfr.wP⟩, ?_, fun b hb ↦ ?_, r.saved.of_same fun q hq ↦ ?_,
    hpc, hrax, hr13⟩
  · refine r.tasks.of_agree fun p' c' hc hb j hj ↦ task _ (entry_inBlock ?_ hj hl.cap)
    exact Nat.lt_of_lt_of_le ((C.Q .xor).idx_lt_of_before hc hb) hfr.le
  · obtain ⟨rfl, h0⟩ := mem_block hb
    have hbl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ'.live := a.blk _ (hl.live _ hb).1 fun hb' ↦ by
      have hin : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by
        have := cap_pos h0
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]
        omega
      exact notOld hv.ptr ⟨_, hb, hin⟩ ⟨_, hb', hin⟩
    exact ⟨hbl, (a.rs.rt.2.1.2.2 _ hbl).1, (hl.live _ hb).2.2⟩
  · -- The saved registers: on the call's stack, above what the resize and the copy write.
    have hscr := h.upper_scr hq
    have hm := BarFix.mapped h.pre.1.2.2 hscr
    have ho := h.pre.2.2.2.1 q hscr
    have off : ¬ (low C.F S q ∨ hdr (rszCtx C m σT dT).hb q ∨ (rszCtx C m σT dT).Fresh q) := fun hw ↦ by
      rcases hw with hw | hw | hw
      · have h1 := (upper_nums h.frameHi hq).1
        have h2 := (low_nums h.frameFit hw).2
        omega
      · have hh : C.Hdr .xor q := show InRange _ 32 q by
          have hw : InRange _ 24 q := hw
          unfold InRange at hw ⊢
          exact Nat.lt_trans hw (by decide)
        exact (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.2.1 hscr
      · rcases hl.fresh_entry hw with hw | hw | ⟨b, hb, hin⟩
        · exact ho hw
        · exact isSome_not_isNone hm hw
        · exact h.stackLive q hscr ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
    exact (a.same q off).trans (r.rsz.same q off).symm

/-! ## The run -/

/-- **`RowSet::append` collects the `XOR` table's chunks' pointers** (x86-64): from the resize's end (`AtResized`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, reaches the job (`AtCopied`), both with a chunk, through the copy, and with none,
where it is already; or an allocation failure's entry (`Stp`: `dst`'s allocation fails). Its only callee is `malloc`, whose contract `hmal` is
the one that `append_resize` takes. -/
theorem append_copy {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtResized K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCopied K0 rt S C m st' ∨ Stp st') st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, r⟩ := hs
  rcases r.cut with ⟨hpc, h0, hrbp, hr13⟩ | ⟨hpc, h0, hrax, hr13⟩
  · have hT := xorTab_at hcode
    have ht := (append_call_pre h).rtab .xor
    have hy := (append_call_pre h).thyp .xor
    have hry : RHyp S (rszCtx C m σT dT).F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb :=
      ⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zHdr q hq)),
        fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zKr q hq)), ht.keepHdr⟩
    refine (copy_spec (Stp := Stp) xor_copyOk hT.seg hT.fail2 hmal hry
      ⟨hpc, h0, σ, hc, cp, r.rsz, r.frame.rsp, r.frame.df, hrbp, hr13⟩).mono fun st' h' ↦ h'.imp_left ?_
    rintro ⟨dp, hpc', σ', hc', cp', hcs, hrsp', hdf', hrax', hr13', -, -⟩
    exact ⟨dS, σT, hv, dT, σ', hc', cp', dp, r.toCopied h hcs.ast hcs.dstOk' hrsp' hdf' hpc' hrax' hr13'⟩
  · exact .done _ (.inl ⟨dS, σT, hv, dT, σ, hc, cp, BitVec.ofNat 64 8,
      r.toCopied h r.rsz (.none h0) r.frame.rsp r.frame.df hpc hrax (by rw [h0]; exact hr13)⟩)

/-- With two threads or more, what the pool's contract needs of the way from the entry holds at the job. -/
theorem AtCopied.way (h : AtCopied K0 rt S C m st) (hc : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc', cp, dp, r⟩ := h
  exact ⟨σ, (EntrySince.of_resize hc.toAppendCallPre r.start r.loop r.rsz).way hc hT⟩

/-- **`dst` is off what the later tables keep and off the workers' scratches.** -/
theorem Copied.dst_off (r : Copied K0 rt S C m dS σT hv dT σ hc cp dp st) (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64}
    (hq : InRange dp (8 * chunksOf (rszCtx C m σT dT).E) q) :
    (∀ t, t ≠ .xor → ¬ ((C.ghost m.dmem).g t).K q) ∧ ¬ C.Scr q := fresh_off h (r.loop.fresh_entry (r.dst.fresh q hq))

/-- **`dst` is off the pool's bytes and its threads'**, with two threads or more. -/
theorem Copied.dst_pool (r : Copied K0 rt S C m dS σT hv dT σ hc cp dp st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {q : BitVec 64} (hq : InRange dp (8 * chunksOf (rszCtx C m σT dT).E) q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := fresh_pool h hT (r.loop.fresh_entry (r.dst.fresh q hq))

end

end

#guard_axioms append_copy
#guard_axioms AtCopied.way
#guard_axioms Copied.dst_off
#guard_axioms Copied.dst_pool

end ProverX64V3Clmul.Trace.Append.Body
