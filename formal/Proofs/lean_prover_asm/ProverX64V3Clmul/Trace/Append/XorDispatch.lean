module

public import ProverX64V3Clmul.Trace.Append.Glue
public import ProverX64V3Clmul.Trace.Append.PubXor

/-!
# The `XOR` table's dispatch, in `RowSet::append` (x86-64)

`XOR` is the first table `RowSet::append` dispatches, and its entry is not the other tables' (`TEntry`):
the function's head reaches part `0`'s head (`TOut`) or, with no parts, the tasks' end (`TEnd`).
From there its phases are the other tables' (`part_loop`, `tend_rstart`, `copy_spec`), but for its
resize (`xresize_spec`) and its publication's head, which calls `__tls_get_addr` (`xpublish_at`).
The call changes the runtime's state (`σ` to `σ'`) and memory (`XCall`), so `XEnd`, where the
dispatch ends, carries the memory and the runtime's state after the call (`d2`, `σ'`) beside the
copy's (`dC`, `σ`).

`xor_dispatch` joins the phases from `TOut`/`TEnd` to `drain`'s call or the inline path.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

variable {σL : RtState} {dS : DataMem}

@[expose] public section

public section

section
variable [Host]

/-- **Where the `XOR` table's dispatch ends**, from the entry `m0`, `IN_TASK` at `xorIt tb`: after
`__tls_get_addr`'s call (`XCall`, from the copy's memory `dC` and runtime state `σ` to `d2` and `σ'`,
what the resize keeps still kept, `RsRt`),
`drain`'s call (`PCall` at `σ'`, from `d2`), the job's invariant (`AppendInv`) for its layout
`tblLayout`, the publication's writes after the call (`pubW`) below `F + 168` in its frame words and
the futex wake's stack, what the dispatch leaves (`DState`); or the inline
path (`PInline`, from `d2`) with the job's invariant and what the dispatch leaves; or a stop. -/
def XEnd (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z Kr : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf tb : BitVec 64)
    (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) (src : Nat → Nat → BitVec 64)
    (bytes : Nat → Nat → UInt8) (cell : BitVec 64) (T w0 : Nat) (st : MachineState) : Prop :=
  (∃ σT hv dT σ hc cp dp dC σ' d2 p wp, XCall F Sw σ σ' dC d2 ∧
    RsRt rt S m0 F Kr (sf + BitVec.ofNat 64 Tbl.xor.H) σ' d2 ∧
    PCall .xor (K0 + Tbl.xor.pOff) Sd rt σ' F (xorIt tb) cell (Q.idx Q.P 0)
      (chunksOf (start + Q.rowsBefore Q.P 0)) dp p wp T w0 Sw d2 st ∧ 2 ≤ T ∧ PoolAt p wp T d2 ∧
    AppendInv Tbl.xor.kind
      (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes) st.data.dmem ∧
    (∀ q, pubW .xor F Sw (xorIt tb) p wp T d2 q → low F S q → frameW .xor F q ∨ wakeSt F Sw q) ∧
    DState .xor rt S m0 σL dS F K Z Kr B Q start tls sf c0 cp0 hc0 σT hv dT σ hc cp dp dC st.data.dmem) ∨
  (∃ σT hv dT σ hc cp dp dC σ' d2, XCall F Sw σ σ' dC d2 ∧
    RsRt rt S m0 F Kr (sf + BitVec.ofNat 64 Tbl.xor.H) σ' d2 ∧
    PInline .xor F (xorIt tb) (Q.idx Q.P 0) (chunksOf (start + Q.rowsBefore Q.P 0)) dp T d2 st ∧
    AppendInv Tbl.xor.kind
      (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes) st.data.dmem ∧
    DState .xor rt S m0 σL dS F K Z Kr B Q start tls sf c0 cp0 hc0 σT hv dT σ hc cp dp dC st.data.dmem) ∨
  AtStop st

/-- **The `XOR` table's dispatch, from part `0`'s head or the tasks' end to `drain`'s call**: under
`grow_one`'s, `malloc`'s, `do_reserve_and_handle`'s, `__tls_get_addr`'s (through its PLT entry) and
the futex wake's contracts, the tasks (`part_loop`), the resize (`tend_rstart`, `xresize_spec`), the
chunks' pointers (`copy_spec`, or none with no rows) and the publication (`xpublish_at`) reach
`drain`'s call with the job's invariant (`table_appendInv`), or the inline path, or a stop (`XEnd`).
The pool's memory `Kp` is kept by the dispatch, live at its start `σL` and in none of the blocks `B`,
as in `table_dispatch`. -/
theorem xor_dispatch {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat} {tb : BitVec 64}
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    (htls : TlsGetAddrSpec rt Sw tb) (hplt : PltJmp "__tls_get_addr")
    {m0 : MachineData} {F : BitVec 64} {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    {Q : Parts} {start : Nat} {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
    {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {cell : BitVec 64} {T w0 : Nat}
    {σE : RtState} (hy : THyp Tbl.xor.H S m0 F K Z B Q start)
    (ht : RTab .xor m0 Kr Z B start (sf + BitVec.ofNat 64 Tbl.xor.H) c0 cp0 hc0)
    (hj : JobSrc .xor m0 B Q start hc0 c0 cp0 src bytes)
    {Kp : BitVec 64 → Prop} (he : PubEntry .xor S Sw Sd F (xorIt tb) cell T w0 σE Kr Kp m0.dmem)
    (hKp : ∀ q, Kp q → K q ∧ InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) (hx : XTls Kr m0.dmem)
    {st : MachineState}
    (h : TOut .xor (K0 + Tbl.xor.tOff) rt S m0 σL dS F K Z B Q start tls sf 0 st ∨
      TEnd .xor (K0 + Tbl.xor.tOff) rt S m0 σL dS F K Z B Q start tls sf st) :
    Eventually (step1 Host.exe)
      (XEnd K0 rt S Sw Sd m0 σL dS F K Z Kr B Q start tls sf tb c0 cp0 hc0 src bytes cell T w0) st := by
  have hp := Tbl.xor.tseg_placed hcode
  obtain ⟨ks, k1, k2, k3, hps, hp1, hp2, hp3⟩ := Tbl.xor.tab_at hcode
  have hpp := Tbl.pseg_placed .xor hcode
  have hpw := Tbl.wseg_placed .xor hcode
  set C := chunksOf (start + Q.rowsBefore Q.P 0) with hC
  have hparts : Eventually (step1 Host.exe)
      (fun st' ↦ TEnd .xor (K0 + Tbl.xor.tOff) rt S m0 σL dS F K Z B Q start tls sf st' ∨ AtStop st') st :=
    h.elim (part_loop .xor hp hy hgrow _ 0 rfl st) fun h ↦ .done _ (.inl h)
  refine Eventually.bind hparts fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inr (.inr h1))
  obtain ⟨σT, hv, hl, hfr, hdone, hry, hrx, hri, hrs⟩ := tend_rstart .xor hp hps hy ht h1
  have hfr3 : WordAt st1.data.dmem (slot F 64) 8 hv.ptr.toNat ∧
      WordAt st1.data.dmem (slot F 72) 8 (Q.idx Q.P 0) ∧ Q.idx Q.P 0 ≤ hv.cap.toNat :=
    ⟨hfr.ptr, hfr.wn, hfr.le⟩
  have hF := hy.frame
  have hsw := he.sw
  -- From the job's start, with the resize's state and `dst`.
  have fin : ∀ {st3 : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64},
      AState rt S m0 Kr (RTabCtx .xor F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT st1.data.dmem hc0)
        σ hc cp C C st3.data.dmem →
      DstAt .xor σ dp C cp st3.data.dmem →
      (∀ q, InRange dp (8 * C) q → σT.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (hc0.block 24) q) →
      (∀ q, InRange dp (8 * C) q → ¬ InRegions (hc.block 24) q ∧
        ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q)) → (C ≠ 0 → (dp, 8 * C) ∈ σ.live) →
      PStart .xor (K0 + Tbl.xor.pOff) F (xorIt tb) (Q.idx Q.P 0) C dp st3.data.dmem st3 →
      Eventually (step1 Host.exe)
        (XEnd K0 rt S Sw Sd m0 σL dS F K Z Kr B Q start tls sf tb c0 cp0 hc0 src bytes cell T w0) st3 := by
    intro st3 σ hc cp dp hs hd hdF hdO hdL hst
    set dC := st3.data.dmem
    have ht3 : TasksAt F hv (Q.idx Q.P 0) dC :=
      ⟨hs.word hF (by omega) hfr.cap, hs.word hF (by omega) hfr.ptr, hs.word hF (by omega) hfr.wn⟩
    have hdO' : ∀ q, InRange dp (8 * C) q → ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q) :=
      fun q hq ↦ (hdO q hq).2
    -- The pool's memory at the copy's end: as at the entry, live.
    have hkp3 : ∀ q, Kp q → dC.get? q = m0.dmem.get? q ∧ InLive σ q ∧ ¬ low F S q := fun q hq ↦ by
      obtain ⟨hK, hL, hn⟩ := hKp q hq
      obtain ⟨h1, -, h3⟩ := hs.fixed q (hL.mono hl.liveL) fun ⟨b, hb, hin⟩ ↦ hn b (ht.bBuf b hb) hin
      exact ⟨h3.trans (hl.keep q hK).1, h1, hy.keepLow q hK⟩
    refine Eventually.mono (xpublish_at hpp hpw htls hplt hry he hx hwake hs.rs hkp3 hst) fun st' h' ↦ ?_
    obtain ⟨σ', d2, hxc, hrs2, h'⟩ := h'
    -- The call's writes: in no live block, below `F + 168` the frame's words or the wake's stack.
    have hxw : ∀ q, (frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨ (dC.get? q).isNone) →
        ¬ InLive σ q ∧ (low F S q → frameW .xor F q ∨ wakeSt F Sw q) := fun q hq ↦
      XCall.w_ok hs.rs hF hsw hq
    rcases h' with ⟨p, wp, hT2, hoff, hpc, hpA⟩ | hin
    · have hW : ∀ q, ((frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨ (dC.get? q).isNone) ∨
          pubW .xor F Sw (xorIt tb) p wp T d2 q) →
          (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
            (low F S q → frameW .xor F q ∨ wakeSt F Sw q) := fun q hq ↦
        hq.elim (fun hq ↦ ⟨.inl (hxw q hq).1, (hxw q hq).2⟩) fun hq ↦
          ⟨(hoff q hq).1.imp (fun h hl ↦ h ((inLive_congr hxc.1).mpr hl)) fun h ↦ (hKp q h).2,
            (hoff q hq).2⟩
      have hso : SameOutside dC st'.data.dmem (fun q ↦ (frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨
          (dC.get? q).isNone) ∨ pubW .xor F Sw (xorIt tb) p wp T d2 q) := fun q hq ↦
        (hpc.2.2.2.2.2.2.2.2.2.1 q fun h ↦ hq (.inr h)).trans (hxc.2.2.2.1 q fun h ↦ hq (.inl h))
      have hrt' := hpc.2.2.2.2.2.1
      have hla : LiveApart σ st'.data.dmem :=
        ⟨hs.rs.rt.2.1.1, hs.rs.rt.2.1.2.1, fun b hb ↦ hrt'.2.1.2.2 b (by rw [hxc.1]; exact hb)⟩
      exact .inl ⟨σT, hv, st1.data.dmem, σ, hc, cp, dp, dC, σ', d2, p, wp, hxc, hrs2, hpc, hT2, hpA,
        table_appendInv .xor hy ht hj hl hfr3 hdone hs hd hdO' hW hsw hso hla hpc.2.2.2.2.2.2.1,
        fun q hq ↦ (hoff q hq).2,
        ⟨hl, ⟨_, rfl, hfr⟩, hdone, hs, hd, ht3.of_pub hF hsw (fun q hq ↦ (hW q hq).2) hso, hfr.le, hdF, hdO, hdL⟩⟩
    · have hso : SameOutside dC st'.data.dmem (fun q ↦ (frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨
          (dC.get? q).isNone) ∨ (frameW .xor F q ∨ InRange (xorIt tb) 1 q ∨ False)) := fun q hq ↦
        (hin.2.2.1.2.2.2.2.2 q fun h ↦ hq (.inr h)).trans (hxc.2.2.2.1 q fun h ↦ hq (.inl h))
      -- The call's and the publication's writes: in no live block, below `F + 168` the frame's.
      have hW : ∀ q, ((frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨ (dC.get? q).isNone) ∨
          (frameW .xor F q ∨ InRange (xorIt tb) 1 q ∨ False)) →
          (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
            (low F S q → frameW .xor F q ∨ wakeSt F Sw q) := fun q hq ↦ by
        rcases hq with hq | hq | hq | hq
        · exact ⟨.inl (hxw q hq).1, (hxw q hq).2⟩
        · exact ⟨.inl (hs.rs.lowOk q (frameW_low hF hq)).2.2, fun _ ↦ .inl hq⟩
        · exact ⟨.inl (hs.rs.keep q (he.pubK q (.inr (.inl hq)))).2.2.2,
            fun hlq ↦ absurd hlq (hry.keepLow _ (he.pubK _ (.inr (.inl hq))))⟩
        · exact hq.elim
      have hk : Kept dC st'.data.dmem := fun q hq ↦ hin.2.2.1.2.2.2.2.1 q (hxc.2.2.1 q hq)
      exact .inr (.inl ⟨σT, hv, st1.data.dmem, σ, hc, cp, dp, dC, σ', d2, hxc, hrs2, hin,
        table_appendInv .xor hy ht hj hl hfr3 hdone hs hd hdO' hW hsw hso (LiveApart.of_kept hs.rs.rt.2.1 hk)
          hin.2.2.1.2.2.1,
        hl, ⟨_, rfl, hfr⟩, hdone, hs, hd, ht3.of_pub hF hsw (fun q hq ↦ (hW q hq).2) hso, hfr.le, hdF, hdO, hdL⟩)
  have hpcJ : ∀ {st3 : MachineState}, st3.pc = Host.addrOf (ks + Tbl.xor.tab.iJob) →
      st3.pc = Host.addrOf (K0 + Tbl.xor.pOff + 0) := fun h3 ↦ by
    obtain ⟨l, hl1, hl2⟩ := Tbl.job_at .xor
    exact h3.trans ((hps.label hl1).symm.trans (hpp.label hl2))
  have hwn : ∀ {d : DataMem} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {X : RCtx},
      X.F = F → X.d0 = st1.data.dmem → AState rt S m0 Kr X σ hc cp j len d →
      WordAt d (slot F 72) 8 (Q.idx Q.P 0) := fun hF' hd hs ↦ by
    subst hF'
    exact hs.word hy.frame (by omega) (hd ▸ hfr.wn)
  refine Eventually.bind (xresize_spec hps hp1 hp2 hmal hres hry hrx hri hrs) fun st2 h2 ↦ ?_
  rcases h2 with ⟨v, h2 | h2⟩ | h2
  · refine Eventually.bind (copy_spec xorTab_copyOk hps hp3 hmal ?hy h2) fun st3 h3 ↦ ?_
    case hy => exact hry
    rcases h3 with ⟨p, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, -, -, -⟩ | h3
    · have hC64 : C < 2 ^ 64 := by
        have := hc.cap.isLt
        have : C ≤ hc.cap.toNat := hcs.ast.capC
        omega
      exact fin hcs.ast.ofTls (hcs.dstAt rfl) (fun q hq ↦ hcs.dstFresh hq)
        (fun q hq ↦ hcs.dstOk q hq) (fun _ ↦ hcs.dst)
        ⟨hpcJ hpc, hrsp, hdf, ItAt.xor, hr13, hC64, hrax, rfl, hwn rfl rfl hcs.ast⟩
    · exact .done _ (.inr (.inr h3))
  · obtain ⟨hpc, hC0, σ, hc, cp, hs, hrsp, hdf, hrax, hr13, -⟩ := h2
    have hC0' : C = 0 := hC0
    have hs' : AState rt S m0 Kr (RTabCtx .xor F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT st1.data.dmem hc0)
        σ hc cp C C st2.data.dmem := by
      rw [hC0']
      exact hs.ofTls
    have hd : DstAt .xor σ (BitVec.ofNat 64 8) C cp st2.data.dmem := by
      rw [hC0']
      exact DstAt.zero (tb := .xor)
    exact fin hs' hd (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega))
      (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega)) (fun h ↦ absurd hC0' h) ⟨hpcJ hpc, hrsp, hdf, ItAt.xor, by rw [hC0']; exact hr13, by omega, hrax,
      rfl, hwn rfl rfl hs⟩
  · exact .done _ (.inr (.inr h2))

end

end

end

end ProverX64V3Clmul.Trace.Append
