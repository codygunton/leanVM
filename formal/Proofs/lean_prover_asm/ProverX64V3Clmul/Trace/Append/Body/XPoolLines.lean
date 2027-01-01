module

public import ProverX64V3Clmul.Trace.Append.Body.XPoolWay
public import ProverX64V3Clmul.Trace.Append.Body.MulEntry

/-!
# The pool's returned lines after the pooled `XOR` publication (x86-64)

`XHead.linesOff`: the lines `l2` that the pool contract's `DrainEnd` returns after the `XOR` table's dispatch are none of the
blocks of the `MUL` table and the later tables (`LinesOff C l2 .mul`), what the `MUL` table's resize needs of the lines that
`PoolWayNew` holds at. A byte of a new line is `RtMem` at the view (`RtStep`): the head's runtime's, unmapped there or in an entry
line. A later table's block is live at the entry and none of the `XOR` table's old buffer (`sfApart`), so by `EntrySince` its
bytes are not the head's runtime's and stay mapped; an entry line is none of the `RowSet`'s blocks (`lineLooseE`). The `XOR`
table's own old buffer is not excluded: the runtime may hand it out again after the resize.

`xor_dropW`: `xor_drop` that ends in `XPoolDroppedW` (`XPoolDropped` and `PoolWayNew`) for the lines `l2`, with `LinesOff C l2 .mul`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The pool's returned lines are none of the `MUL` table's blocks or the later tables', nor the parts'**
(`LinesOff C l2 .mul`): from the head `r` at `mL`, the view `md` of `drain`'s call that keeps `mL`'s memory, and the pool
contract's `DrainEnd` from `md` with the lines `l2`. -/
theorem XHead.linesOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem)
    {job : Job} {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2) : LinesOff C l2 .mul := by
  have hP := h.toAppendCallPre
  have hK := xview_kept x w hk
  have hla := hP.la
  have hES : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  obtain ⟨-, -, hlines2, -⟩ := hE.step
  intro i hi _
  refine ⟨fun t ht hb ↦ ?_, fun hb ↦ ?_⟩
  swap
  · -- A block of the parts: live at the entry, not the `XOR` table's old buffer, no entry line.
    have hL := hlines2 i hi
    generalize lineBlock (l2 i) = b at hb hL
    have hl0 : b ∈ C.σ.live := hP.blk_live (List.mem_append_right _ hb)
    have hpos : 0 < b.2 := (hla.2.2 _ hl0).2.2.2.2.1
    have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have hin0 : InLive C.σ b.1 := ⟨b, hl0, hq0⟩
    have hbuf : ¬ InRegions ((C.hc0 .xor).block 24) b.1 := fun ⟨b', hb', hin'⟩ ↦
      inRange_live_apart hla hl0 (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))))
        (fun e ↦ h.bpOther b hb (e ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) hq0 hin'
    rcases hL _ hq0 with h1 | h1 | ⟨j, hj, h1⟩
    · rcases hES.own _ h1 with h2 | h2 | h2
      · exact InLive.not_own hla hin0 h2
      · exact isSome_not_isNone (InLive.mapped hla hin0) h2
      · exact hbuf h2
    · have hm := hES.kept _ (fun h2 ↦ h2.elim (InLive.not_own hla hin0) hbuf) (InLive.mapped hla hin0)
      exact isSome_not_isNone (hK _ hm) h1
    · exact inRange_live_apart hla (lineLiveE hP hT hj h1) hl0
        (fun e ↦ hP.linesB hT j hj (e ▸ List.mem_append_right _ hb)) h1 hq0
  have hne : t ≠ .xor := fun e ↦ by subst e; simp [Tbl.idx] at ht
  have hL := hlines2 i hi
  generalize lineBlock (l2 i) = b at hb hL
  have hl0 : b ∈ C.σ.live := hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
  have hpos : 0 < b.2 := (hla.2.2 _ hl0).2.2.2.2.1
  have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
  have hin0 : InLive C.σ b.1 := ⟨b, hl0, hq0⟩
  have hbuf : ¬ InRegions ((C.hc0 .xor).block 24) b.1 := fun ⟨b', hb', hin'⟩ ↦
    inRange_live_apart hla hl0 (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))))
      (fun e ↦ hP.sfApart t .xor hne b hb (e ▸ CallG.buf_sfBlk hb')) hq0 hin'
  rcases hL _ hq0 with h1 | h1 | ⟨j, hj, h1⟩
  · rcases hES.own _ h1 with h2 | h2 | h2
    · exact InLive.not_own hla hin0 h2
    · exact isSome_not_isNone (InLive.mapped hla hin0) h2
    · exact hbuf h2
  · have hm := hES.kept _ (fun h2 ↦ h2.elim (InLive.not_own hla hin0) hbuf) (InLive.mapped hla hin0)
    exact isSome_not_isNone (hK _ hm) h1
  · exact lineLooseE hP hT (.inr (.inr ⟨b, CallG.mem_sfBlks hb, hq0⟩)) j hj h1

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to its frees' end with the pool's way** (`.LBB507_105`): `xor_drop`, with
`PoolWayNew` for the frees' last runtime and the lines `l2` that the pool contract's `DrainEnd` returns (`XHead.poolWay`), and those
lines none of the blocks of the `MUL` table on (`XHead.linesOff`), from the same witnesses (`AtXOpen.winW`, the view of `o`,
`xor_release'`'s `DrainEnd` and `Woken`). -/
theorem xor_dropW {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (s95 : MachineState) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat),
      XPoolDroppedW K0 rt S C m hv hc dp cp σ2 l2 s95 s ∧ LinesOff C l2 .mul) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hrsp, hrdi, -, -, -, -⟩ := hv
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hk : Kept (xmW C o.data).dmem (xview K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [hmem]; exact Open.put_off hq
  refine (xor_release' hd h hcode hpT h56 hbud ho r x).bind fun s95 ⟨hpc, _, _, hR, hwk, _, σ2, l2, hE⟩ ↦ ?_
  exact (XHead.poolDrop hcode h hT hfree r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hR hpc).mono
    fun s hs ↦ ⟨s95, σ2, l2, XHead.poolWay h hT r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hwk hR hs,
      XHead.linesOff h hT r w wk hk hE⟩

end

end

#guard_axioms XHead.linesOff
#guard_axioms xor_dropW

end ProverX64V3Clmul.Trace.Append.Body
