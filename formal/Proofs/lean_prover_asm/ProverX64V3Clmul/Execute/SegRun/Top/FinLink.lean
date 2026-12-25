module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Pool.FinishCall.AtSite
public import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverAsm.Heavy

/-!
# `segments::run` at `finish` (x86-64): `AtFin` to `finish_spec`

At the cut `AtFin` (directive `3625`, `.LBB485_567`, asm line 198287 of the pin), `finish`'s
precondition `FinishPre` is assembled by `FinishCall.finishPre_of` from:

- the cut's facts `SegRun.AtCut` (`AtFin.cut`): `HeadPre`, `FixOuts`, and from `FixOuts.outLow`
  the bound `L < 2 ^ 55`;
- the runtime's state (`RtAt`, from `Sofar.rtPre`);
- the frame (`FrameSite`, `AtFin.frameSite`): `finish`'s stack `finS` is `segments::run`'s callees'
  stack below its frame, the call's own stack (`scratchRet`, `stk_iff`), from `Sofar.rtPre` and
  `Sofar.stackLive`; with the entry's RSP `8` past a multiple of `16` (`SegRunPre.align`) and the
  fixups' job's chain (the frame's `[704, 1048)`, which the job's walk reads) below `2 ^ 63`
  (`FixupsInv.low`; `hchain`, explicit: no existing fact bounds the stack's addresses);
- the frame's words (`AtFin.slots`, `HeadSlots`): `steps` at `272` (`la`), the run's state at `120`
  (`ra`), the `RowSet` at `992` (`ra + 48`) and the pair mask at `984`; the outputs' end at `104`
  (`AtFin.wEnd`, `AtFin.model`'s words at `24`, `16` and `104`);
- the run's counts (`AtFin.runCounts`, `ObjsHeld`'s `RunAt.counts`): the `Vec` at `ra + 24`, its
  pointer `tot` and length `P`;
- `steps`' header (`AtFin.lanesHdr`, from `ObjsHeld`);
- the dispatching thread's pool environment (`PoolSite`) and the rest by dispatch (`FixRest`,
  `CntRest`, `FinRest`): explicit hypotheses.

**The pair mask.** The prologue stores `2 ^ 55 - 2` at `R + 984` (asm lines 194641-194643:
`movabsq $36028797018963952, %rax; leaq 14(%rax), %rax; movq %rax, 984(%rsp)`; template
`Serial.headW`'s `⟨0, 992, 8, .lit 36028797018963966⟩`, `Top/Serial/Base.lean`, carried as
`HeadSlots.mask` to every cut); no other instruction of `segments::run` writes it. `finish` reads it
in its parts (asm lines 199318-199319, `.LBB485_743`: `movq 16(%rsp), %rcx; andq 984(%rsp), %rcx`,
`FinishCall.tA_S`), where `L & (2 ^ 55 - 2) = 2 (L / 2)` for `L < 2 ^ 55` (`FinishCall.and_mask55`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Pool.FinishCall (FinishPre FinishPost FrameSite FixRest CntRest FinRest finishPre_of
  finish_spec)
open ProverX64V3Clmul.Runtime (PoolSite)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

@[expose] public section

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- **`steps`' header at `AtFin`**: the Keccak steps' `Vec` at `la` (`ObjsHeld`). -/
theorem AtFin.lanesHdr (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ h0 len0, VecHdrAt st.data.dmem c.la h0 len0 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, hk, -, -, -, -, -, hv, -⟩ := hobj
  exact ⟨hk, _, hv⟩

/-- `finish`'s stack for its calls: `segments::run`'s callees' (`walk::<Mem>`'s frame and `S`),
below its frame. -/
abbrev finS (c : Ctx) : Nat := c.S + WalkMem.walkFrame

private theorem sub_ofNat_toNat {x : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

/-- **`finish`'s stack is the call's own** (`scratchRet` of `segments::run`'s stack). -/
theorem stk_iff (c : Ctx) (d : DataMem) (q : BitVec 64) :
    Pool.FinishCall.stk c.R (finS c) q ↔ scratchRet (c.virt d) (c.S + segRunFrame) q := by
  have h1 : finS c = c.S + WalkMem.walkFrame := rfl
  have h2 : segRunFrame = 2448 + WalkMem.walkFrame := rfl
  have e : c.R - BitVec.ofNat 64 (finS c + 8) =
      rspOf (c.virt d) - BitVec.ofNat 64 (c.S + segRunFrame) := by
    show rspOf c.m0 - 2440#64 - BitVec.ofNat 64 (finS c + 8) =
      rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    congr 2
    omega
  unfold Pool.FinishCall.stk scratchRet
  rw [e, show finS c + 2456 = c.S + segRunFrame + 8 by omega]

/-- **The outputs' end at `AtFin`** (`R + 104`): the outputs' `Vec` (`AtFin.model`: base at `24`,
length at `16`, end at `104`) is the cut's (`HeadPre`: `base`, `L`). -/
theorem AtFin.wEnd (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L T : Nat}
    (hh : Pool.FinishCall.HeadPre c.R it base L T st.data.dmem) :
    WordAt st.data.dmem (c.R + 104#64) 8 (base + BitVec.ofNat 64 (584 * L)).toNat := by
  obtain ⟨_, gs, _, ob, _, -, -, -, -, -, -, -, -, h24, h104, h16, -⟩ := h.model
  have eL : L = gs.length := hh.wL.2.symm.trans h16.2
  have eb : base = ob := BitVec.eq_of_toNat_eq (hh.wBase.2.symm.trans h24.2)
  rw [eL, eb]
  exact h104

/-- **The run's counts at `AtFin`**: the `Run`'s `bytecode_count` `Vec` at `ra + 24`
(`ObjsHeld`'s `RunAt.counts`). -/
theorem AtFin.runCounts (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ hc P, VecHdrAt st.data.dmem (c.ra + 24#64) hc P := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, hc, pcs, _, _, -, hr, -⟩ := hobj
  exact ⟨hc, pcs, hr.counts⟩

/-- **The runtime's state at `AtFin`**, from `Sofar.rtPre`. -/
theorem AtFin.rtAt (h : AtFin c s t yp p n es' bl own σ tb st) : RtAt c.rt σ st.data.dmem := by
  have hp := h.base.sofar.rtPre
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩

/-- **The frame at `AtFin`** (`FrameSite` on `finS`): from the call's stack (`Sofar.rtPre`: data
memory not wrapping, not the runtime's, off its GOT slots; `Sofar.stackLive`: off every live block),
the entry's RSP `8` past a multiple of `16`, and the fixups' job's chain (the frame's
`[704, 1048)`) below `2 ^ 63`. -/
theorem AtFin.frameSite (h : AtFin c s t yp p n es' bl own σ tb st)
    (halign : (rspOf c.m0).toNat % 16 = 8) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63) :
    FrameSite (finS c) c.R σ st.data.dmem := by
  obtain ⟨⟨hS1, hS2, hmap⟩, -, hla, hown, -, hgot⟩ := h.base.sofar.rtPre
  have hS1' : c.S + segRunFrame ≤ (rspOf c.m0).toNat := hS1
  have hS2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hS2
  have h1 : finS c = c.S + WalkMem.walkFrame := rfl
  have h2 : segRunFrame = 2448 + WalkMem.walkFrame := rfl
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2440 := sub_ofNat_toNat (by omega)
  refine ⟨⟨by rw [hR]; omega, by rw [hR]; omega⟩, by rw [hR]; omega, hchain,
    fun q hq ↦ ?_, fun l hl i hi hin ↦ hgot l hl i hi ((stk_iff c st.data.dmem _).1 hin),
    fun q hq ↦ ?_⟩
  · have hq' := (stk_iff c st.data.dmem q).1 hq
    refine ⟨?_, hown q hq'⟩
    have e : q = (rspOf (c.virt st.data.dmem) - BitVec.ofNat 64 (c.S + segRunFrame)) +
        BitVec.ofNat 64 (q - (rspOf (c.virt st.data.dmem) - BitVec.ofNat 64 (c.S + segRunFrame))).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact hmap _ hq'
  · rintro ⟨b, hb, hin⟩
    have hq' := (stk_iff c st.data.dmem q).1 hq
    have e : q = b.1 + BitVec.ofNat 64 (q - b.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
      unfold NoWrap
      rw [sub_ofNat_toNat hS1']
      omega
    refine NativeRustcX64.Apart.not_inRange (h.base.sofar.stackLive b hb) (hla.2.2 b hb).2.1 hnw hin ?_
    rw [← e]
    exact hq'

/-- **`FinishPre` at `AtFin`**: from the cut's facts (`SegRun.AtCut`, as `AtFin.cut` gives them),
the thread's pool environment (`PoolSite`), `steps`' header (`AtFin.lanesHdr`) and the rest by
dispatch (`FixRest`, `CntRest`, `FinRest`); the frame's words and the runtime's state from `AtFin`.
`finish`'s stack is `finS c`, the run's state `ra`, `steps` `la`, the `RowSet` `ra + 48`, the counts
the run's (`AtFin.runCounts`: `P` at `hc.ptr`). -/
theorem AtFin.finishPre (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    (halign : (rspOf c.m0).toNat % 16 = 8) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63)
    {Sw Sd Sa Sr Sm Sap Sf : Nat} {cell tbk : BitVec 64} {seg : Nat → BitVec 64} {w0 : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {h0 hc : VecHdr} {len0 P : Nat}
    {B0 : List UInt8} {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) (hcnt : VecHdrAt st.data.dmem (c.ra + 24#64) hc P)
    (F : FixRest (finS c) Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest (finS c) Sa c.R it base c.ra hc.ptr seg L P c.threads σ tbs off lines cell
      st.data.dmem)
    (N : FinRest (finS c) Sw Sd Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads σ tbs off
      lines fx c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem) :
    FinishPre c.rt (finS c) Sw Sd Sa Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads w0 σ
      tbs off lines fx sb c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem := by
  obtain ⟨_, hs⟩ := h.slots
  have wMask : WordAt st.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) := by
    rw [show (2 ^ 55 - 2 : Nat) = 36028797018963966 by norm_num]
    exact hs.mask
  have e32 : c.ra + 24#64 + 8#64 = c.ra + 32#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e40 : c.ra + 24#64 + 16#64 = c.ra + 40#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have rsTot : WordAt st.data.dmem (c.ra + 32#64) 8 hc.ptr.toNat := by rw [← e32]; exact hcnt.2.1
  have rsP : WordAt st.data.dmem (c.ra + 40#64) 8 P := by rw [← e40]; exact hcnt.2.2.1
  exact finishPre_of hcut.head hcut.outs PS h.rtAt (h.frameSite halign hchain) hs.la wMask hs.ra
    (h.wEnd hcut.head) rsTot rsP hs.rows hhdr F C N

/-- **`finish` from `AtFin`** (`L567` to `L752`): under `finish_spec`'s contracts, with `FinishPre`
from `AtFin.finishPre`, the machine stops or reaches `FinishPost`. -/
theorem AtFin.finish (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (hdk : DfKept)
    (h : AtFin c s t yp p n es' bl own σ tb st) {it base : BitVec 64} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    (hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma c.ra L c.threads fx sb
      st.data.dmem)
    (halign : (rspOf c.m0).toNat % 16 = 8) (hchain : c.R.toNat + 1048 ≤ 2 ^ 63)
    {Sw Sd Sa Sr Sm Sap Sf : Nat} (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat}
    (hdrain : DrainSpecRaceFree c.rt Sd cell off) {kf kc : Nat}
    (htrF : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec c.rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true c.rt Sr)
    (hcpy : MemcpySpec Sm) {tbk : BitVec 64}
    (happ : ProverX64V3Clmul.Trace.Append.RowSetAppendSpec c.rt Sap Sw Sd tbk) (hfree : FreeSpec c.rt Sf)
    {seg : Nat → BitVec 64} {w0 : Nat} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {h0 hc : VecHdr} {len0 P : Nat} {B0 : List UInt8}
    {ln : Nat → BitVec 64} {nl : Nat → Nat}
    (PS : PoolSite c.threads it cell w0 σ tbs off lines st.data.dmem)
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) (hcnt : VecHdrAt st.data.dmem (c.ra + 24#64) hc P)
    (F : FixRest (finS c) Sw Sd c.R it cell base L c.threads σ tbs off lines fx sb st.data.dmem)
    (C : CntRest (finS c) Sa c.R it base c.ra hc.ptr seg L P c.threads σ tbs off lines cell
      st.data.dmem)
    (N : FinRest (finS c) Sw Sd Sr Sm Sap Sf c.R it cell base c.ra hc.ptr seg L P c.threads σ tbs off
      lines fx c.la h0 len0 B0 ln nl tbk (c.ra + 48#64) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost c.k c.rt (finS c) Sw Sd Sa Sr Sm Sap
      c.R it cell base c.ra hc.ptr seg L P c.threads w0 σ tbs off lines fx c.la h0 len0 B0 ln nl tbk
      st.data.dmem st') st :=
  finish_spec hp hdk hwake hdrain htrF htrC hS halloc hres hcpy happ hfree
    (h.finishPre hcut halign hchain PS hhdr hcnt F C N) h.base.at'.1 h.base.at'.2 h.base.df

end

end

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finishPre
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish

end ProverX64V3Clmul.Execute.SegRun.Top
