module

public import ProverX64V3Clmul.Trace.Append.Body.SetEntry
public import ProverX64V3Clmul.Trace.Append.Set
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `SET` table's resize, copy and job's head, from its tasks' end (x86-64)

The `SET` table's resize and copy (`setTab.seg`, from `.LRowSetAppend_222`, block 271) have the `MUL` table's directives: the
allocation's setup at 17, its loop at 26, `malloc`'s return at 30, the copy at 55, the job at 203. Its
own constants: the header at `F`'s `RowSet` `+ 64`, chunks of `262144` bytes (`Tbl.set.cb`, `16384` `SET` rows), the reserve's
call `.LRowSetAppend_299`, the failures `.LRowSetAppend_691` (a chunk) and `.LRowSetAppend_698` (`dst`). Its walks are the main
branch's (`setTab_rszOk`, `setTab_copyOk`) and its leaves its own (`setMalOk`), so the shared proofs hold for it:

- `set_rstart`: `tab_rstart` from `TEnd .set` (`SetEndAt`) to the resize's start, for `tblCtx C .set`;
- `set_to_job`: `tab_to_job`, the resize and the copy, to the job (`MJob`, directive 203, the copy's end) or a stop.

The job's head is NOT the `MUL` table's: it has one more instruction, so `IN_TASK`'s test (`cmpb $0, (%r12)`) is directive 215
(block 305's 12), not 214. Its walk (`setJobHW`, 203 to 215) writes the `MUL` table's job's words (`XWords`, `F + 96` included,
at 214) and, unlike the `MUL` table, stores the task count (the word at `F + 72`) at `F + 24`; it keeps R15 (the `MUL` table loads
the count into R15). `set_job_words` states it as it is (`SJobAt`, the write set `sJobW`).

`set_end_words`: from `SetEndAt`, the job's words at `IN_TASK`'s test, R12 the frame's word at `F + 8`, for the body's `AState`;
with two threads or more `PoolWay` at the job's runtime (`PoolWay.of_loop`, `PoolWay.of_resizeL`, `PoolWay.of_writeL`); `IN_TASK`
still `0`: not the runtime's at the loop's start (`SetEndAt`), so kept by the loop, the resize and the job's head.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

-- The `SET` table's job's head, from the job to `IN_TASK`'s test.
sym_walk setJobHW := run setTab.seg (jumpTable setTab.seg) [215] 203 frS

/-- `SET`'s leaves after `malloc`. -/
theorem setPostLeaves : ∀ lf ∈ malPostL setTab, PostLeafOk setTab 26 55 lf := by
  intro lf hlf
  simp only [malPostL, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;>
    dsimp only [Leaf.withAl, Leaf.withStop, malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]
  · post_fail
  · post_next
  · post_last
  · post_dead

@[expose] public section

/-- The frame's bytes that the `SET` table's job's head writes: the job's words (`jobW`) and the task count at `F + 24`. -/
def sJobW (F q : BitVec 64) : Prop := jobW F q ∨ InRange (slot F 24) 8 q

section
variable [Host]

/-- **At the `SET` table's `IN_TASK` test** (directive 215), the runtime at `σ`: the job's state (`AState`, `dst`) at its memory
`dJ`; from there memory changed only in `sJobW` (or the call's stack, which the head does not write); the job's words
(`XWords`); the task count `n` at `F + 24`, `dJ`'s word at `F + 72`; RSP the frame, R13 the chunks' count, R12 the frame's word
at `F + 8`, R15 the job's `r15`. -/
def SJobAt (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (r15 : BitVec 64)
    (σ : RtState) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 215) ∧ ∃ hc cp dp, ∃ dJ : DataMem,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) dJ ∧ DstOk X σ hc cp dp dJ ∧
    Kept dJ st.data.dmem ∧ SameOutside dJ st.data.dmem (fun q ↦ sJobW X.F q ∨ callSt X.F S q) ∧
    XWords X.F (chunksOf X.E) dp st.data.dmem ∧
    (∃ n, WordAt st.data.dmem (slot X.F 24) 8 n ∧ ∀ v, WordAt dJ (slot X.F 72) 8 v → n = v) ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧
    reg st.data .r12 = X.tls ∧ reg st.data .r15 = r15

end

end

public section

/-! ## The frame's arithmetic -/

theorem sJobW_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : sJobW F q) : low F S q := by
  rcases h with h | h
  · exact jobW_low hF h
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e24 := hF.slot_toNat (o := 24) (by omega)
  unfold low
  rw [Sym.inRange_iff (by omega)]
  rw [Sym.inRange_iff (by omega)] at h
  omega

/-- The frame's offsets that the `SET` table's job's head writes are `sJobW`'s or the return slot. -/
theorem sWritten_w {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hin : InRange (F - 8#64) 176 q)
    (h : ∃ ab ∈ [((0 : Nat), (8 : Nat)), (32, 40), (104, 136), (144, 160)],
      ab.1 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < ab.2) :
    sJobW F q ∨ callSt F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e24 := hF.slot_toNat (o := 24) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  have hq := (Sym.inRange_iff (by omega)).mp hin
  have hoff : (q - (F - 8#64)).toNat = q.toNat - (F.toNat - 8) := by
    have := q.isLt
    have := F.isLt
    rw [BitVec.toNat_sub]
    omega
  obtain ⟨ab, hab, ha1, ha2⟩ := h
  rw [hoff] at ha1 ha2
  unfold sJobW jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl | rfl | rfl <;> dsimp only at ha1 ha2 <;> omega

/-- `SET`'s allocation leaves. -/
theorem setMalOk : MalOk setTab := ⟨fun L hL ↦ by rw [List.mem_singleton.mp hL]; decide +kernel, setPostLeaves⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}

/-- At the `SET` table's `IN_TASK` test, a byte off `low`, the table's header and the fresh bytes is the resize's start's. -/
theorem SJobAt.byte {r : BitVec 64} {σ : RtState} {st : MachineState} (h : SJobAt k rt S m0 K X r σ st)
    (hF : FrameFit S X.F) {q : BitVec 64} (hlo : ¬ low X.F S q) (hh : ¬ hdr X.hb q) (hfr : ¬ X.Fresh q) :
    st.data.dmem.get? q = X.d0.get? q := by
  obtain ⟨-, hc, cp, dp, dJ, hs, -, -, hsame, -⟩ := h
  rw [hsame q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ hlo (callSt_low hF h')]
  exact hs.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hh hfr

/-- At the `SET` table's `IN_TASK` test, a byte the resize keeps (off `low`) is the entry's. -/
theorem SJobAt.keepK {r : BitVec 64} {σ : RtState} {st : MachineState} (h : SJobAt k rt S m0 K X r σ st)
    (hF : FrameFit S X.F) {q : BitVec 64} (hlo : ¬ low X.F S q) (hK : K q) : st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, hc, cp, dp, dJ, hs, -, -, hsame, -⟩ := h
  rw [hsame q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ hlo (callSt_low hF h')]
  exact (hs.rs.keep q hK).1

/-- **`SET`'s job's head**: from the job (`MJob`, directive 203) to `IN_TASK`'s test (215), R12 and R15 kept. -/
theorem set_job_words (hp : Placed setTab.seg k) (hy : RHyp S X.F K X.hb) {st : MachineState}
    (h : MJob k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ, SJobAt k rt S m0 K X (reg st.data .r15) σ st') st := by
  obtain ⟨hpc, σ, hc, cp, dp, hs, hd, hrsp, hdf, hrax, hr13, hr12⟩ := h
  have hF := hy.frame
  have hC64 : chunksOf X.E < 2 ^ 64 := by
    have := hs.capC
    have := hc.cap.isLt
    omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (X.F - 8#64, 176) := rfl
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp setJobHW hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hwi : writesIn [0] setJobHW.S0 = true := by decide
  have hko : keepsOff 0 176 [(0, 8), (32, 40), (104, 136), (144, 160)] setJobHW.S0.mem = true := by decide
  have hk01 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hpt : ∀ {x : Int} (o : Nat), x = ((o + 8 : Nat) : Int) → (Sym.ptr 0 x).eval env = slot X.F o :=
    fun o hx' ↦ ptr_slot X.F o hx'
  have hr13v : ((Sym.reg .r13).eval env).toNat = chunksOf X.E := by
    show (reg st.data .r13).toNat = _
    rw [hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
  have w1 : XWords X.F (chunksOf X.E) dp d1.dmem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := frame_write hm1 hb0 (o := 96) (by omega)
        (wroteAt_get (show wroteAt 0 (96 + 8) 8 (.ptr 0 144) setJobHW.S0.mem = true by decide))
      rwa [hpt (x := 144) 136 rfl] at this
    · have := frame_write hm1 hb0 (o := 104) (by omega)
        (wroteAt_get (show wroteAt 0 (104 + 8) 8 (.reg .r13) setJobHW.S0.mem = true by decide))
      rwa [hr13v] at this
    · have := frame_write hm1 hb0 (o := 112) (by omega)
        (wroteAt_get (show wroteAt 0 (112 + 8) 8 (.reg .rax) setJobHW.S0.mem = true by decide))
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm1 hb0 (o := 120) (by omega)
        (wroteAt_get (show wroteAt 0 (120 + 8) 8 (.reg .r13) setJobHW.S0.mem = true by decide))
      rwa [hr13v] at this
    · have := frame_write hm1 hb0 (o := 136) (by omega)
        (wroteAt_get (show wroteAt 0 (136 + 8) 8 (.ptr 0 64) setJobHW.S0.mem = true by decide))
      rwa [hpt (x := 64) 56 rfl] at this
    · have := frame_write hm1 hb0 (o := 144) (by omega)
        (wroteAt_get (show wroteAt 0 (144 + 8) 8 (.ptr 0 112) setJobHW.S0.mem = true by decide))
      rwa [hpt (x := 112) 104 rfl] at this
  have w24 : ∃ n, WordAt d1.dmem (slot X.F 24) 8 n ∧ ∀ v, WordAt st.data.dmem (slot X.F 72) 8 v → n = v :=
    ⟨_, frame_write hm1 hb0 (o := 24) (by omega)
      (wroteAt_get (show wroteAt 0 (24 + 8) 8 (.load 0 80 8) setJobHW.S0.mem = true by decide)), fun v hv ↦ by
        have hv64 : v < 2 ^ 64 := hv.2 ▸ wordOf_lt_pow st.data.dmem (slot X.F 72) 8
        rw [show (Sym.load 0 80 8).eval env = BitVec.ofNat 64 v from frame_load (o := 72) rfl rfl hv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hv64]⟩
  have hout : ∀ q, ¬ InRange (X.F - 8#64) 176 q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    get?_of_unwritten hm1 hwf.toWFRo (rs := [0]) hwi fun r' hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb0] at hb
      cases hb
      exact hq hin
  refine .done _ ⟨σ, rfl, hc, cp, dp, st.data.dmem, hs, hd, hk01, fun q hq ↦ ?_, w1, w24,
    (hm1.regs .rsp _ rfl).trans (fb_add8 X.F), hm1.df.trans hdf, (hm1.regs .r13 _ rfl).trans hr13,
    (hm1.regs .r12 _ rfl).trans hr12, hm1.regs .r15 _ rfl⟩
  simp only [not_or] at hq
  obtain ⟨hj, hcs⟩ := hq
  by_cases hin : InRange (X.F - 8#64) 176 q
  · exact frame_same hm1 hwf.toWFRo hb0 (rs := []) hwi
      (P := fun i ↦ ∃ ab ∈ [((0 : Nat), (8 : Nat)), (32, 40), (104, 136), (144, 160)], ab.1 ≤ i ∧ i < ab.2)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
      (fun hin' hP ↦ (sWritten_w hF hin' hP).elim hj hcs) (fun r' hr ↦ by cases hr)
  · exact hout q hin

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `SET` table's resize's start and hypotheses, at its tasks' end** (`tab_rstart` for the `SET` table). -/
theorem set_rstart (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData} {σL : RtState}
    {K : BitVec 64 → Prop} {st : MachineState}
    (hT : TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it
      C.sf st)
    (hhdr : ∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) (g : TabGap .set S C m m0 σL K) :
    ∃ σT hv, RStart (K0 + b271Offset) (tblCtx C .set σT st.data.dmem) st ∧
      RHyp S C.F K (tblCtx C .set σT st.data.dmem).hb ∧ RFacts setTab (tblCtx C .set σT st.data.dmem) ∧
      RInit rt S m K (tblCtx C .set σT st.data.dmem) st.data.dmem ∧
      LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .set (C.Q .set) C.F C.it C.sf hv ((C.Q .set).idx (C.Q .set).P 0)
        (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0 :=
  tab_rstart rfl rfl (((setSeg_placed hcode).label (j := Tbl.set.iEnd) rfl).symm.trans
    ((setTab_at hcode).seg.label (j := 0) rfl)) h hT hhdr g

/-- **`SET`'s resize and copy, to the job** (`tab_to_job` at the `SET` table's code), or a stop. -/
theorem set_to_job (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts setTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart (K0 + b271Offset) X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MJob (K0 + b271Offset) rt S m0 K X st' ∨ AtStop st') st :=
  tab_to_job setTab_rszOk setMalOk setTab_copyOk (setTab_at hcode) hmal hres hy hx hi h

/-- **From the `SET` table's tasks' end to its `IN_TASK` test** (x86-64): from `SetEndAt`, for a call with `AppendCallSite`, the
pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the loop's end (`LoopRt`, `TFrame`,
`DoneAt` at the runtime `σT`); then the resize, the copy and the job's head, to `SJobAt` for the context `tblCtx C .set` at the
tasks' end, the bytes `setKr C m` kept, with two threads or more `PoolWay` at the job's runtime `σ`, and `IN_TASK` `0`, not
`σ`'s; or a stop. -/
theorem set_end_words (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    ∃ σT hv, LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .set (C.Q .set) C.F C.it C.sf hv ((C.Q .set).idx (C.Q .set).P 0)
        (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0 ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ r15 σ, SJobAt (K0 + b271Offset) rt S m (setKr C m)
          (tblCtx C .set σT st.data.dmem) r15 σ st' ∧ (2 ≤ C.T → PoolWay rt C m σ l st'.data.dmem) ∧
          WordAt st'.data.dmem C.it 1 0 ∧ ¬ σ.own C.it) ∨ AtStop st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨-, hT, hhdr, hit0, hown, g, hw0, -⟩ := hE
  obtain ⟨σT, hv, hst, hy, hx, hi, hl, hfr, hdone⟩ := set_rstart hcode hP hT hhdr g
  refine ⟨σT, hv, hl, hfr, hdone, ?_⟩
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have hitLow : ¬ low C.F S C.it := fun hl' ↦ hfx.2.2.2.1 (hP.low_scr hl')
  have hmap0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.set.H) q → C.Hdr .set q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have hnotHdr : ¬ hdr (tblCtx C .set σT st.data.dmem).hb C.it := fun hh ↦
    (hP.hdrApart .set C.it (hdr32 hh)).2.2.1 hii
  -- `IN_TASK` at the tasks' end: as at the loop's start; not fresh for the resize.
  have hit2 : WordAt st.data.dmem C.it 1 0 := hit0.of_agree fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hl.same _ fun h' ↦ h'.elim hitLow fun h' ↦ h'.elim hown (isSome_not_isNone hmap0)
  have hnotFresh : ¬ (tblCtx C .set σT st.data.dmem).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · rcases hl.ownL _ ho with h' | h'
      · exact hown h'
      · exact isSome_not_isNone hmap0 h'
    · have := hit2.1 0 (by decide)
      rw [add_ofNat_zero] at this
      exact isSome_not_isNone this hn
    · exact hfx.2.2.1 ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  -- `PoolWay` at the tasks' end.
  have hwT : 2 ≤ C.T → PoolWay rt C m σT l st.data.dmem := fun hT2 ↦ PoolWay.of_loop h hT2 (hw0 hT2).1 hl
  refine (set_to_job hcode hmal hres hy hx hi hst).bind fun st3 h3 ↦ ?_
  rcases h3 with h3 | h3
  swap
  · exact .done _ (.inr h3)
  refine (set_job_words (setTab_at hcode).seg hy h3).mono fun st4 h4 ↦ ?_
  obtain ⟨σ, h4⟩ := h4
  have h4' := h4
  obtain ⟨-, hc, cp, dp, dJ, hs, -, hk, hsame, -⟩ := h4'
  refine .inl ⟨_, σ, h4, fun hT2 ↦ ?_, ?_, fun ho ↦ hnotFresh (hs.ownR _ ho)⟩
  · -- The resize writes `low`, its header and fresh bytes; the job's head `low`.
    have w1 := PoolWay.of_resizeL (X := tblCtx C .set σT st.data.dmem) h hT2 (hwT hT2)
      (fun _ hi hp _ hb ↦ (hw0 hT2).2.buf (t' := .set) (Nat.le_refl _) hi hp hb) hs rfl
      (fun b hb ↦ CallG.mem_sfBlks (CallG.buf_sfBlk hb)) (fun b hb ↦ hl.liveL b (g.bufLive b hb))
      fun q hq ↦ ⟨.set, hdr32 hq⟩
    refine PoolWay.of_writeL h hT2 .set w1 hk hsame fun q hq ↦ ?_
    have hlow : low C.F S q := hq.elim (sJobW_low hF) (callSt_low hF)
    exact ⟨.inl (hP.low_scr hlow), (hs.rs.lowOk q hlow).2.1,
      GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega)⟩
  · exact hit2.of_agree fun i hi' ↦ by
      obtain rfl : i = 0 := by omega
      rw [add_ofNat_zero]
      exact SJobAt.byte h4 hF hitLow hnotHdr hnotFresh

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setMalOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SJobAt.keepK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_job_words
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_rstart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_to_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_words
