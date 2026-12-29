module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.StepLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Witness
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HeadOn
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe

/-!
# `walk::<Segment>`'s op handlers lifted to the loop (x86-64)

An op handler's contract (`Op.lean`) is stated at its own entry over `OpCtx`; the loop asks
`OpOk` (`Inv.lean`) over the loop's state. This file turns the one into the other, for any op
handler:

- `OpPre.toOp`: the loop at an op handler's entry (`OpPre`, `OpModel`) gives the handler's
  precondition (`SegWalk.OpPre`) over `Ctx.opc`, the handler's context there.
- `KeepB`, `FwFree`: the frame's bytes the loop needs kept (the fixed locals, `fp`, `next_free`,
  the step count), and a decidable check that a handler's frame writes (`frameW`) miss them.
- `ExitOk k e`: from the handler's error exit `e`, with the error at `192(%rsp)` (`ErrAt`) and the
  registers `ErrExitRegs` names, the code copies the error to the result and reaches the error exit
  10251, the loop's state kept. `exit_of_leaf`: from a walk from `e` to 10251 whose leaf copies the
  error's 104 bytes.
- `op_post`: the handler's end in the model's terms (`OpOut`: the back edge with `OpNext`, an
  error exit with `OpErrOut`, or a stop) gives `OpPost`, by `On.of_opStep` and `ExitOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (Run Op runOpS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **An op handler's context** at the loop's state `s` at `m`, the op the pc's (`OpPre.regs`'). -/
abbrev Ctx.opc (c : Ctx) (s : LS) (m : MachineData) : OpCtx :=
  c.octx s (opAddr c s.r.pc) (s.r.bytecodeCount s.r.pc - 1) m

/-- **The frame's bytes an op handler leaves for the loop**: the fixed locals, `fp` (`124`),
`next_free` (`524`), the step count (`1384`). -/
def KeepB (c : Ctx) (p : BitVec 64) : Prop :=
  slotBytes c p ∨ InRange (c.slot 124) 4 p ∨ InRange (c.slot 524) 4 p ∨ InRange (c.slot 1384) 8 p

/-- `KeepB`'s ranges `(offset, bytes)` from `R`. -/
def keepOffs : List (Nat × Nat) :=
  slotOffs ++ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8), (2744, 56), (124, 4),
    (524, 4), (1384, 8)]

/-- `keepOffs` but `fp`'s (`124`): the bytes a handler that sets `fp` (`JUMP`) leaves. -/
def keepOffsN : List (Nat × Nat) :=
  slotOffs ++ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8), (2744, 56), (524, 4),
    (1384, 8)]

/-- **A handler's frame writes miss the ranges `keeps`**: each range `(offset, bytes)` of
`frameW`'s list, inside the frame and not empty, misses each of `keeps`. -/
def FwFreeIn (keeps l : List (Nat × Nat)) : Bool :=
  l.all fun q ↦ decide (q.1 + 8 + q.2 ≤ frameRegBytes) && decide (0 < q.2) &&
    keeps.all fun r ↦ decide (q.1 + q.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.1)

/-- **A handler's frame writes miss `KeepB`** (`keepOffs`). -/
def FwFree (l : List (Nat × Nat)) : Bool := FwFreeIn keepOffs l

/-- **From the error exit `e` to the walk's** (10251), through the frame's scratch `sc` (ranges
`(offset, bytes)` from `R`): from the loop at `s`, the error at `errOff e` (`192(%rsp)` but at
`AllocDyn`'s 9896) owning `eb` and the registers the exit copies from (`ErrExitRegs`, over a
handler's context `oc` at the loop's RSP), the code reaches 10251 with the error at the result,
the loop still at `s`, every step to the exit a step to there, the frame kept but `sc`. The run `E` holds the loop's regions (`FixedIn`). -/
def ExitOk [Host] (E : RunCfg) (k e : Nat) (sc : List (Nat × Nat)) : Prop :=
  ∀ (c : Ctx) (s : LS) (oc : OpCtx) (st : MachineState) (eb : List Region), FixedIn E c → oc.R = c.R →
    On c s st.data → st.pc = Host.addrOf (k + e) →
    ErrAt st.data.dmem (c.R + BitVec.ofNat 64 (errOff e)) eb →
    ErrExitRegs oc e st.data →
    Eventually E.tr (fun st' ↦ st'.pc = Host.addrOf (k + 10251) ∧ On c s st'.data ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) ∧ ErrAt st'.data.dmem c.res eb ∧
      ∀ p, c.inFrame p → (∀ r ∈ sc, ¬ InRange (c.slot r.1) r.2 p) →
        st'.data.dmem.get? p = st.data.dmem.get? p) st

/-- `ExitOk` through more scratch. -/
theorem ExitOk.mono [Host] {E : RunCfg} {k e : Nat} {sc sc' : List (Nat × Nat)} (h : ExitOk E k e sc)
    (hsub : ∀ r ∈ sc, r ∈ sc') : ExitOk E k e sc' := fun c s oc st eb hI hR hon hpc herr hregs ↦
  (h c s oc st eb hI hR hon hpc herr hregs).monoR fun _ ⟨hpc', hon', hst, herr', hfr⟩ ↦
    ⟨hpc', hon', hst, herr', fun p hp hn ↦ hfr p hp fun r hr ↦ hn r (hsub r hr)⟩

/-- A scratch range `r` as a walk's write range of region `0` (`limW`). -/
def scLim (r : Nat × Nat) : Nat × Nat × Nat := (0, r.1 + 8, r.1 + 8 + r.2)

/-- **The row's fields are the model's**: for every step of the op `op` from `s` to `(r', mem')` with its
emit `e` (`runOpE`, `e`'s instruction the op's kind), table `t` is `e`'s and `fs` its row's fields, the
counts and the bytecode count those before the step. -/
def OpFields (c : Ctx) (s : LS) (op : Op) (r' : Run) (ks' : Array LeanVM.Semantics.KeccakState)
    (mem' : SegMem GPow) (t : Nat) (fs : List (Nat × Nat × Nat)) : Prop :=
  ∀ prog e, ProverX64V3Clmul.Execute.WalkMem.OpIns op e.ins →
    ProverAsm.Model.Execute.runOpE c.plan prog s.ks s.r op s.mem = .ok (((r', ks'), e), mem') →
    ProverX64V3Clmul.Execute.WalkMem.tableOf e.ins = t ∧
      ProverX64V3Clmul.Execute.WalkMem.rowFields e
        (ProverAsm.Model.Trace.rowCounts e (ProverAsm.Model.Segments.segCnt s.mem))
        (s.r.bytecodeCount s.r.pc - 1) = fs

/-- **An op handler's end in the model's terms**, the op `op` run from the loop's state `s` at
`m`, the handler's frame writes `fw`, its error exits `exits`: at the back edge (9534) with
`OpNext` to `mem'`, `runOpS` stepping to `(r', mem')` (the Keccak steps kept), `r'` keeping
`next_free`, the step count, the streams and the bytecode counts, its pc a `u32`, at most one row
recorded, its fields the model's (`OpFields`), and the pending counts drained; at an error exit with `OpErrOut`, `runOpS` failing; or a
stop. -/
def OpOut [Host] (E : RunCfg) (k : Nat) (c : Ctx) (s : LS) (op : Op) (m : MachineData)
    (fw : BitVec 64 → Prop) (exits : List Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧ ∃ (r' : Run) (mem' : SegMem GPow) (t : Nat) (fs : List (Nat × Nat × Nat)),
      runOpS c.plan s.ks s.r op s.mem = .ok ((r', s.ks), mem') ∧
      OpNext (c.opc s m) fw mem' r'.pc r'.fp t fs st.data ∧
      OpFields c s op r' s.ks mem' t fs ∧
      (r'.nextFree = s.r.nextFree ∧ r'.steps = s.r.steps ∧ r'.streams = s.r.streams ∧
        r'.bytecodeCount = s.r.bytecodeCount) ∧ r'.pc < 2 ^ 32 ∧
      (∀ t, mem'.seg.rows t ≤ s.mem.seg.rows t + 1) ∧ mem'.seg.pending = #[] ∧
      mem'.seg.nbump = 0) ∨
  (∃ e ∈ exits, st.pc = Host.addrOf (k + e) ∧ ∃ f tag,
      runOpS c.plan s.ks s.r op s.mem = .error f ∧ OpErrOut (c.opc s m) fw tag e st.data) ∨
  E.Stp st

end

public section

theorem keepOffs_ok :
    keepOffs.all (fun r ↦ decide (r.1 + 8 + r.2 ≤ frameRegBytes) && decide (0 < r.2)) = true := by
  decide

section
variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
/-- A `KeepB` byte is in one of `keepOffs`' ranges. -/
theorem keepB_offs {p : BitVec 64} (h : KeepB c p) :
    ∃ r ∈ keepOffs, InRange (c.slot r.1) r.2 p := by
  have hm : ∀ {r : Nat × Nat}, r ∈ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8),
      (2744, 56), (124, 4), (524, 4), (1384, 8)] → r ∈ keepOffs := List.mem_append_right _
  rcases h with ((⟨w, hw, h⟩ | h | h | h | h | h | h) | h | h | h)
  · exact ⟨w, List.mem_append_left _ hw, h⟩
  · exact ⟨(1392, 4), hm (by simp), h⟩
  · exact ⟨(1088, 4), hm (by simp), h⟩
  · exact ⟨(1840, 8), hm (by simp), h⟩
  · exact ⟨(1456, 8), hm (by simp), h⟩
  · exact ⟨(1832, 8), hm (by simp), h⟩
  · exact ⟨(2744, 56), hm (by simp), h⟩
  · exact ⟨(124, 4), hm (by simp), h⟩
  · exact ⟨(524, 4), hm (by simp), h⟩
  · exact ⟨(1384, 8), hm (by simp), h⟩

omit [Kraken.Labels] in
/-- A `KeepB` byte is in `keepOffs`' range `r`, as numbers. -/
theorem keepB_range (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} (h : KeepB c p) :
    ∃ r ∈ keepOffs, (c.R - 8#64).toNat + (r.1 + 8) ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + (r.1 + 8) + r.2 := by
  obtain ⟨r, hr, hp⟩ := keepB_offs h
  have hok := List.all_eq_true.1 keepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨r, hr, slot_range hnw hok.1 hok.2 hp⟩

omit [Kraken.Labels] in
/-- **A `KeepB` byte is the frame's.** -/
theorem keepB_inFrame (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} (h : KeepB c p) :
    c.inFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := keepB_range hnw h
  have hok := List.all_eq_true.1 keepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

omit [Kraken.Labels] in
/-- **Ranges `l` that `FwFreeIn keeps` passes miss `keeps`' ranges** inside the frame. -/
theorem scratch_miss {keeps l : List (Nat × Nat)} (hl : FwFreeIn keeps l = true)
    (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} {r : Nat × Nat} (hr : r ∈ keeps)
    (hr1 : r.1 + 8 + r.2 ≤ frameRegBytes) (hr2 : 0 < r.2) (hp : InRange (c.slot r.1) r.2 p)
    {q : Nat × Nat} (hq : q ∈ l) (hw : InRange (c.slot q.1) q.2 p) : False := by
  obtain ⟨h1, h2⟩ := slot_range (c := c) hnw hr1 hr2 hp
  have hq' := List.all_eq_true.1 hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hq'
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq'
  have hqr := slot_range (c := c) hnw hq1 hq2 hw
  have := hq3 r hr
  omega

omit [Kraken.Labels] in
/-- **A byte of slot `o`'s `n` bytes, as numbers**: region `0`'s offsets `[o + 8, o + 8 + n)`
(`slot_range`'s converse). -/
theorem slot_of_range (hnw : NoWrap (c.R - 8#64) frameRegBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameRegBytes) {p : BitVec 64}
    (h1 : (c.R - 8#64).toNat + (o + 8) ≤ p.toNat) (h2 : p.toNat < (c.R - 8#64).toNat + (o + 8) + n) :
    InRange (c.slot o) n p := by
  have hF : frameRegBytes = 2808 := rfl
  unfold NoWrap at hnw
  rw [hF] at hnw hle
  have hta : (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
    rw [← c.slot_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hta]; omega), hta]
  exact ⟨h1, h2⟩

omit [Kraken.Labels] in
/-- **A handler's frame writes miss the ranges `keeps`**, given `FwFreeIn`: a byte the handler
writes (`frameW` over a context at RSP `R`) is in no range `r` of `keeps` inside the frame. -/
theorem frameW_miss {oc : OpCtx} (hR : oc.R = c.R) {keeps l : List (Nat × Nat)}
    (hl : FwFreeIn keeps l = true) (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64}
    (hw : frameW oc l p) {r : Nat × Nat} (hr : r ∈ keeps) (hr1 : r.1 + 8 + r.2 ≤ frameRegBytes)
    (hr2 : 0 < r.2) (hp : InRange (c.slot r.1) r.2 p) : False := by
  obtain ⟨h1, h2⟩ := slot_range (c := c) hnw hr1 hr2 hp
  unfold frameW at hw
  rw [hR] at hw
  rcases hw with hw | ⟨q, hq, hw⟩
  · change InRange (c.R - 8#64) 8 p at hw
    have hnw' := hnw
    unfold NoWrap at hnw'
    have hF : frameRegBytes = 2808 := rfl
    have hnw8 : (c.R - 8#64).toNat + 8 ≤ 2 ^ 64 := by omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8] at hw
    omega
  · exact scratch_miss hl hnw hr hr1 hr2 hp hq hw

omit [Kraken.Labels] in
/-- **Scratch that `FwFree` passes misses `KeepB`.** -/
theorem keepB_scratch {sc : List (Nat × Nat)} (hsc : FwFree sc = true)
    (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} (hk : KeepB c p) :
    ∀ r ∈ sc, ¬ InRange (c.slot r.1) r.2 p := fun _ hq hw ↦ by
  obtain ⟨r, hr, hp⟩ := keepB_offs hk
  have hok := List.all_eq_true.1 keepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact scratch_miss hsc hnw hr hok.1 hok.2 hp hq hw

omit [Kraken.Labels] in
/-- **A handler's frame writes miss `KeepB`**, given `FwFree`. -/
theorem frameW_free {s : LS} {m : MachineData} {l : List (Nat × Nat)} (hl : FwFree l = true)
    (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} (hw : frameW (c.opc s m) l p)
    (hk : KeepB c p) : False := by
  obtain ⟨r, hr, hp⟩ := keepB_offs hk
  have hok := List.all_eq_true.1 keepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact frameW_miss rfl hl hnw hw hr hok.1 hok.2 hp

omit [Kraken.Labels] in
/-- **`fp`'s bytes (`124`) are none of the other bytes the loop keeps** (`keepOffsN`). -/
theorem keepN_fp (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64}
    (hk : slotBytes c p ∨ InRange (c.slot 524) 4 p ∨ InRange (c.slot 1384) 8 p)
    (hf : InRange (c.slot 124) 4 p) : False := by
  have key : ∀ r ∈ keepOffsN, InRange (c.slot r.1) r.2 p → False := fun r hr hp ↦ by
    have hok := List.all_eq_true.1 (show keepOffsN.all (fun r ↦
      decide (r.1 + 8 + r.2 ≤ frameRegBytes) && decide (0 < r.2)) = true by decide) r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact scratch_miss (l := [(124, 4)]) (by decide) hnw hr hok.1 hok.2 hp List.mem_cons_self hf
  have hm : ∀ {r : Nat × Nat}, r ∈ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8),
      (2744, 56), (524, 4), (1384, 8)] → r ∈ keepOffsN := List.mem_append_right _
  rcases hk with ((⟨w, hw, h⟩ | h | h | h | h | h | h) | h | h)
  · exact key w (List.mem_append_left _ hw) h
  · exact key (1392, 4) (hm (by simp)) h
  · exact key (1088, 4) (hm (by simp)) h
  · exact key (1840, 8) (hm (by simp)) h
  · exact key (1456, 8) (hm (by simp)) h
  · exact key (1832, 8) (hm (by simp)) h
  · exact key (2744, 56) (hm (by simp)) h
  · exact key (524, 4) (hm (by simp)) h
  · exact key (1384, 8) (hm (by simp)) h

/-- **The frame's `KeepB` bytes kept** to a handler's end whose writes miss them. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.OpEnd.keeps {s : LS} {m m' : MachineData}
    {fw : BitVec 64 → Prop} (hE : OpEnd (c.opc s m) fw m') (h : On c s m)
    (hfw : ∀ p, fw p → ¬ KeepB c p) :
    ∀ p, KeepB c p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
  hE.keep p (keepB_inFrame (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2 hp)
    fun hf ↦ hfw p hf hp

end

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {op : Op} {m : MachineData}

/-- **A byte of the frame stays data memory** over a step on the segment's machine and the rows' tables. -/
theorem On.frame_kept (h : On c s m) {σ' : RtState} {W : BitVec 64 → Prop} {m' : MachineData}
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt s.σ σ' W (fun p ↦ InRegions s.h.blocks p ∨ InRegions (rowBlocks s.rs) p) m m') {p : BitVec 64} (hp : c.inFrame p) :
    (m'.dmem.get? p).isSome := by
  obtain ⟨h1, h2⟩ := h.held.frame_mapped hp
  refine hf.1 p (fun h' ↦ ?_) h1
  rcases h' with h' | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
  · exact h2 h'
  · exact h.held.frame_apart (.inl hb) hp hin
  · exact h.held.frame_apart (.inr (LS.rows_blocks hb)) hp hin

/-- **What a call on the segment writes is in the loop's regions.** -/
theorem On.segW_reg (h : On c s m) {q : BitVec 64} (hq : SegW c.sa s.h s.mem.seg c.pg c.n q) :
    InRegions (s.regions c) q := by
  have hmemS : ∀ {r}, r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g →
      r ∈ s.regions c := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  rcases hq with hin | ⟨r, hr, hin⟩ | hin
  · exact ⟨_, hmemS List.mem_cons_self, hin⟩
  · exact ⟨r, hmemS (mem_segRegions hr), hin⟩
  · obtain ⟨r, hr, hin⟩ := ownCells_page h.on.held hin
    exact ⟨r, hmemS hr, hin⟩

/-- **The program's sites by their bytes** (`sitesFoot`) over the handler's context
`Ctx.hctx`, from the loop's `SitesOk`. -/
theorem On.sites_foot (h : On c s m) (q : BitVec 64) (sid : Nat) :
    SitesFoot (c.hctx s q sid m) (sitesFoot m.dmem (BitVec.ofNat 64 c.ph.program.toNat)) := by
  have hmemF : frameReg c.R ∈ s.regions c :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨hsa, hfoot⟩ := h.held.sites
  refine SitesFoot.of_sitesAt hsa fun p hp ↦ ?_
  obtain ⟨ho, hreg, htb, hstk⟩ := hfoot p hp
  refine ⟨ho, fun hw ↦ hreg (h.segW_reg hw), htb, ?_⟩
  rintro (hp' | hp')
  · change scratchRet m (c.hS + 8) p at hp'
    unfold scratchRet at hp'
    rw [h.rsp, show c.hS + 8 + 8 = c.hS + 16 by omega] at hp'
    exact hstk hp'
  · exact hreg ⟨_, hmemF, hp'⟩

/-- **What every handler's precondition holds, from the loop's**: at a state of the loop (`On`)
with the iteration's locals and R10 the segment, `HCore` over the handler's context `Ctx.hctx`,
for any hint or op address `q` and stream `sid`. -/
theorem On.hcore (h : On c s m) (hit : IterLocals c s.r.pc s.r.fp m.dmem)
    (hr10 : reg m .r10 = c.sa) (hpg : ∀ k, segOwn s.mem.seg k = true → k < pageCells * c.n)
    (q : BitVec 64) (sid : Nat) : HCore (c.hctx s q sid m) := by
  have H := h.held
  obtain ⟨-, -, i136, i64, i128, i96, i104⟩ := hit
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap h.on.rt.1
    rwa [h.rsp, c.win_eq] at this
  have hmemF : frameReg c.R ∈ s.regions c :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hseg0 : WordAt m.dmem (c.slot 0) 8 c.sa.toNat :=
    h.slot (w := (0, 8, c.sa.toNat)) (by simp [slotWords])
  rw [Ctx.slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hseg0
  refine
    { rsp := h.rsp
      on := h.on
      align := h.align
      frame := H.frame
      lookupsOff := H.lookupsOff
      ownPaged := hpg
      r10 := hr10
      locals := ⟨hseg0, i64, lt_of_wordAt4 H.fp, ⟨i96, i104⟩, i128, i136,
        h.slot (w := (496, 8, (c.sa + 192#64).toNat)) (by simp [slotWords])⟩
      sites := ?_
      errConsts := ?_ }
  · exact ⟨_, h.sites_foot q sid⟩
  · obtain ⟨hEB, hEr⟩ := H.errConsts
    refine ⟨hEB, fun r hr ↦ ?_⟩
    obtain ⟨hnw, hno, hap, hot, hst⟩ := hEr r hr
    refine ⟨hnw, ?_, fun i hi ↦ ?_⟩
    · show Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 8)
      unfold Apart at hst ⊢
      omega
    have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := inRange_off0 hi
    have notR : ¬ InRegions (s.regions c) (r.1 + BitVec.ofNat 64 i) := fun ⟨q, hq, hq'⟩ ↦
      not_inRange_of_apart' hnw (H.disj.1 q hq) (hap q hq) hin hq'
    refine ⟨hno _ ⟨r, List.mem_singleton_self _, hin⟩, ?_, fun hw ↦ notR (h.segW_reg hw), ?_⟩
    · rintro (h1 | h1)
      · change scratchRet m (c.hS + 8) _ at h1
        unfold scratchRet at h1
        rw [h.rsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at h1
        exact not_inRange_of_apart' hnw hnwW hst hin h1
      · exact notR ⟨_, hmemF, h1⟩
    · have hT := h.on.held.table
      obtain ⟨hTa, hTb⟩ := hot r List.mem_cons_self
      rintro (ht | ⟨y, hy, b, hb, hpb⟩)
      · exact not_inRange_of_apart' hnw hT.2.1 hTa hin ht
      · change s.tb = some y at hy
        rw [hy] at hT
        obtain ⟨-, -, -, -, -, -, -, -, hdj, -⟩ := hT
        exact not_inRange_of_apart' hnw (hdj.1 b (List.mem_cons_of_mem _ hb)) (hTb y hy b hb)
          hin hpb

/-- **The handler's precondition from the loop's**: at an op handler's entry (`OpPre`), the op's
state `OpModel`, the handler's `SegWalk.OpPre` over `Ctx.opc`. -/
theorem OpPre.toOp (P : OpPre c s op m) (M : OpModel s) : SegWalk.OpPre (c.opc s m) := by
  have H := P.on.held
  obtain ⟨i12, i184, -, -, -, -, -⟩ := P.iter
  exact
    { toHCore := P.on.hcore P.iter P.r10 P.ownPaged (opAddr c s.r.pc) 0
      regs := P.regs
      opLocals := ⟨i12, i184, H.fp, P.cnt⟩
      rows := H.rows
      pending := M.drained
      rowsSeg := H.rowsSeg
      rowsEmpty := H.rowsEmpty
      rowsTable := H.rowsTable
      rowsStack := fun b hb ↦ H.stack b (List.mem_append_left _ (LS.rows_blocks hb)) }

/-- **From a walk to the walk's error exit**: a walk from `e` to 10251 from a state `S0` the loop
matches (`hSA` by default), its leaf RSP `R`, R15 kept, writing only the result's 104 bytes, those
of the error at `errOff e` (`hres`, given the exit's registers), and the frame's scratch `sc`
inside the frame, which `frameFree` passes. -/
theorem exit_of_leaf (hE : E.Ok) (hpl : Placed code k) (sc : List (Nat × Nat)) {jt : List (Nat × Nat)} {e : Nat}
    {S0 S : SState} (hw : run code jt [10251] e S0 = some [⟨[], S, .at 10251⟩])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    (hww : writesWithin S ((1, 0, 104) :: sc.map scLim) = true)
    (hres : ∀ (c : Ctx) (s : LS) (oc : OpCtx) (m m' : MachineData), oc.R = c.R → On c s m →
      ErrExitRegs oc e m → Match (c.env m [] [] 0) S m' → ∀ i < errBytes,
        m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
          m.dmem.get? (c.R + BitVec.ofNat 64 (errOff e) + BitVec.ofNat 64 i))
    (hS0 : ∀ (c : Ctx) (s : LS) (m : MachineData), On c s m → Match (c.env m [] [] 0) S0 m := by
      exact fun _ _ _ h ↦ h.match0)
    (hin : sc.all (fun r ↦ decide (r.1 + 8 + r.2 ≤ frameRegBytes)) = true := by decide)
    (hok : frameFree true [] (sc.map scLim) = true := by decide) :
    ExitOk E k e sc := by
  intro c s oc st eb hI hR h hpc herr hregs
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hwf : (c.env st.data [] [] 0).WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  refine hI.walk hE hpl hw hwf ⟨trivial, trivial⟩ hpc (hS0 c s st.data h)
    ⟨fun st' ⟨hm, _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  have hok' := h.frameFree_ok (ex := []) (ret := 0) hok
  obtain ⟨hon, hst, herr', hfr⟩ := h.err_exit_res hwf hm hrsp hr15 hww
    (fun p hp ↦ ⟨(hok' p hp).1, fun h ↦ (hok' p hp).2 (.inl h), fun h ↦ (hok' p hp).2 (.inr (.inl h)),
      fun h ↦ (hok' p hp).2 (.inr (.inr ⟨rfl, h⟩))⟩) herr
    (hres c s oc st.data st'.data hR h hregs hm)
  refine ⟨hpc', hon, hst, herr', fun p hp hn ↦ hfr p hp ?_⟩
  -- A byte of the leaf's scratch is in a range of `sc`.
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have hb0 : (c.env st.data [] [] 0).regions[0]? = some (c.R - 8#64, frameRegBytes) := rfl
  rw [show (scLim r).1 = 0 from rfl, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hle := of_decide_eq_true (List.all_eq_true.1 hin r hr)
  have e : (scLim r).2.2 = r.1 + 8 + r.2 := rfl
  exact hn r hr (slot_of_range hnw hle h1 (by omega))

/-- **An op handler's end lifted to the loop's** (`OpPost`), for a handler that may write `fp`
(`124`, `JUMP`): its frame writes `fw` miss `KeepB` but `fp`'s bytes. The back edge by
`On.of_opStep`; an error exit by `On.of_opStep` (the run's state `s.r`, `fp` the word the exit
finds at `124`) then `ExitOk`; a stop. An op's exits have the error at `192(%rsp)` (`hoff`). -/
theorem op_post_fp (hR : E.Ok) (hI : LoopIn E c s m) (P : OpPre c s op m) {fw : BitVec 64 → Prop}
    (hfw : ∀ p, fw p → KeepB c p → InRange (c.slot 124) 4 p)
    {exits : List Nat} {sc : List (Nat × Nat)} (hsc : FwFree sc = true)
    (hex : ∀ e ∈ exits, ExitOk E k e sc) (hoff : ∀ e ∈ exits, errOff e = 192)
    {st : MachineState}
    (ho : OpOut E k c s op m fw exits st) : Eventually E.tr (OpPost E c k s op m) st := by
  have h := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have sub : ∀ {p}, slotBytes c p ∨ InRange (c.slot 524) 4 p ∨ InRange (c.slot 1384) 8 p →
      KeepB c p := fun hp ↦ by
    rcases hp with hp | hp | hp
    exacts [.inl hp, .inr (.inr (.inl hp)), .inr (.inr (.inr hp))]
  -- The loop's kept bytes but `fp`'s, kept to an end whose writes are `fw`.
  have keepN : ∀ {m' : MachineData}, OpEnd (c.opc s m) fw m' → ∀ p,
      slotBytes c p ∨ InRange (c.slot 524) 4 p ∨ InRange (c.slot 1384) 8 p →
      m'.dmem.get? p = m.dmem.get? p := fun hE p hp ↦
    hE.keep p (keepB_inFrame hnw (sub hp)) fun hf ↦ keepN_fp hnw hp (hfw p hf (sub hp))
  rcases ho with ⟨hpc, r', mem', t, fs, hrun, hN, hfs, hr', hpcLt, hrows, hpend, hnb⟩ |
    ⟨e, he, hpc, f, tag, hrun, hE⟩ | hs
  · have hk := keepN hN.toOpEnd
    obtain ⟨σ', h', tb', rs', hstep, hra, hnew⟩ := hN.step
    rw [← List.append_nil (rowBlocks rs')] at hstep
    obtain ⟨hon, hstp, -⟩ := h.of_opStep hstep (fun _ hp ↦ hp) hra
      (fun _ hb ↦ absurd hb List.not_mem_nil) hN.rsp hN.df hN.r15 hk hN.fp hr'
    exact .done _ (.inl ⟨fun p hp ↦ hk p (.inl hp),
      .inl ⟨hpc, _, hon, hstp, hrun, ⟨hrows, hpend, hnb⟩, hN.pc, hpcLt, lt_of_wordAt4 hN.fp,
        fun prog e hi he ↦ by
          obtain ⟨ht, hf⟩ := hfs prog e hi he
          rw [ht, hf]
          exact hnew⟩⟩)
  · have hk := keepN hE.toOpEnd
    obtain ⟨σ', h', mem', tb', rs', eb, hstep, hra, herr, -, hfresh, hownE⟩ := hE.err
    -- `fp`'s bytes stay mapped: the run's `fp` is the word there.
    have hfp : WordAt st.data.dmem (c.slot 124) 4 (wordOf st.data.dmem (c.slot 124) 4) :=
      ⟨fun i hi ↦ h.frame_kept hstep.frame (keepB_inFrame hnw (.inr (.inl (inRange_off0 hi)))), rfl⟩
    let r' : Run := { s.r with fp := wordOf st.data.dmem (c.slot 124) 4 }
    obtain ⟨hon, hstp, hebK⟩ := h.of_opStep (r' := r') hstep (fun _ hp ↦ hp) hra
      (ErrAt.pos herr) hE.rsp hE.df hE.r15 hk hfp ⟨rfl, rfl, rfl, rfl⟩
    have herr0 : ErrAt st.data.dmem (c.R + BitVec.ofNat 64 (errOff e)) eb := by
      rw [hoff e he]
      exact herr
    refine (hex e he c _ (c.opc s m) st eb (hI.fixed hR) rfl hon hpc herr0 hE.regs).monoR
      fun st' ⟨hpc', hon', hlift, herr', hfr⟩ ↦ .inl ⟨fun p hp ↦ ?_,
        .inr ⟨hpc', _, eb, f, hon', hlift hstp, herr', fun b hb hin ↦ ?_, hrun, hownE⟩⟩
    · rw [hfr p (keepB_inFrame hnw (.inl hp)) (keepB_scratch hsc hnw (.inl hp))]
      exact hk p (.inl hp)
    · have h1 := hfresh b hb
      have h2 := hebK b hb
      simp only [LS.afterOp, LS.blocks, List.mem_append, not_or] at hin h1 h2
      tauto
  · exact .done _ (.inr hs)

/-- **An op handler's end lifted to the loop's** (`OpPost`), its frame writes `fw` missing
`KeepB` (`op_post_fp`). -/
theorem op_post (hR : E.Ok) (hI : LoopIn E c s m) (P : OpPre c s op m) {fw : BitVec 64 → Prop} (hfw : ∀ p, fw p → ¬ KeepB c p)
    {exits : List Nat} {sc : List (Nat × Nat)} (hsc : FwFree sc = true)
    (hex : ∀ e ∈ exits, ExitOk E k e sc) (hoff : ∀ e ∈ exits, errOff e = 192)
    {st : MachineState}
    (ho : OpOut E k c s op m fw exits st) : Eventually E.tr (OpPost E c k s op m) st :=
  op_post_fp hR hI P (fun p hw hk ↦ (hfw p hw hk).elim) hsc hex hoff ho

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.OpPre.toOp
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_of_leaf
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.op_post_fp
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.op_post

end ProverX64V3Clmul.Execute.SegWalk.Loop
