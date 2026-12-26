module

public import ProverX64V3Clmul.Ntt.Transform.ValHoDrain
public import ProverX64V3Clmul.Ntt.Transform.ValHoSeg

/-!
# The hand-over's dispatch's head

`Call.ho_hinG`: what `Call.seg_ho` takes at the hand-over's head (`c1231`), the kit's facts there (`KitInP`) with the
caller's facts `Call.HoHd`, from the fact at `c1231`, for `drain`'s contract and precondition on either route. The
kit's context is `Call.kctx w0`, `w0` the dispatcher's `WORKER_ID`; the runtime and the scratches are the chosen
ones of `Call.DoneAt` (`Call.hoRt`); the output's bytes `Call.hoBfD`. `Call.ho_hin` is the linearizable route
(`drain`'s contract `Call.ho_drain`'s); `Call.ho_hinRF` (`ValHoRF`) the race-free one.

The site's facts `Call.hoValK` are those of either path: `drain`'s (`Call.HoRun`, `HeapOld` of the same
run, on either of `drain`'s routes) or the inline path's (`HandOver.hoVal`). `drain`'s precondition beyond
`DrainPre` (`Call.hoPreD`) is `DrainInLin` with no output byte, `drain`'s stack within `transform`'s, RDI the pool
and two threads at least: with them the
output's bytes at the head are off `drain`'s stack and the pool's counter. They are fixed before the head.

Named hypotheses (held Statement drafts, or facts still to prove):
- `Call.HoHead` at the head: the rest of the job's invariant (the call slot's word, `j.Inv`, the heap off the job's
  regions) and the tasks' readiness; the heap's blocks off `transform`'s stack, `IN_TASK`, the bytes a dispatch
  reads and the cuts' argument regions; the job's run precondition, invariant, readiness and heap at `drain`'s entry from the head's
  (`pub`, as the publication keeps them);
- `hSR`: the trampoline's code realizing the claims' steps at `drain`'s entry, the machine's heap gaining only
  allowed blocks (`StepsRealizedOk`);
- the held drafts: `hslot`, `hs4` (rev 3's (4), rev 4), `hJA`, `hFA`, `hFrs`, `Call.FreshOff` (rev 3's (3) and
  (4), rev 5's (B)), `HoLinOk` (`SinkAdmissible`'s linearizable branch with rev 6), `HoGuard`;
- the contracts: `DrainSpecLinearizable`, `HandOverSpec` (`HandOver.handOver_spec` proves it at the closure's placement), `FutexWakeSpec`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

namespace Call
variable [Host] (c : Call)

/-- **The hand-over's call's run through `drain`**, on either of `drain`'s routes: the claims of a tiling of the
tasks, in some order, up to `Same`, outside the call's own bytes (`transform`'s stack, with two threads or more the
`Pool` and what the pool's threads write late), the cells and what the runtime could change at the call but for blocks new and kept; the job's heap in
place, gaining only blocks the call allocated or old lines it gave up (`HeapOld`), all of the one run (`JobValOld`). It
does not bound the new live blocks: a block leaked outside the heap has no stated contents (`TransformPostAt`). The
race-free route's order keeps each worker's claims, a permutation. -/
def HoRun (σc : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  JobValOld c.T c.hoN c.hoEff c.j.Same
    (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨
      (2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q))) c.cellsF c.sc.tbs
    c.sc.off c.H σc lines σ' lines' m m'

/-- **What the hand-over's dispatch did** (the site's `Val`): `drain`'s facts on either route (`Call.HoRun`, its own
bytes in the kit's call's stack, the `Pool` or what the threads write late) or the inline path's (`HandOver.hoVal`, the loop's stack the
kit's frame's lowest `16` bytes and the callees'). The kit's context's stack does not depend on the dispatcher's
worker. Both of `drain`'s routes give the same form, so one disjunct takes them both. -/
def hoValK (σ : RtState) (l : Nat → BitVec 64 × Nat) (σ' : RtState) (l' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  c.HoRun σ l σ' l' m m' ∨
    HandOver.hoVal c.hoArgs c.hoN (fun q ↦ InRange (c.kctx 0).base 16 q ∨ InRange (c.kctx 0).lo ((c.kctx 0).S - 8) q)
      σ l σ' l' m m'

end Call

section
variable [Host] {c : Call}

/-- **The hand-over's facts at its head still to prove** (named), at the head's data `d`, the runtime and the
scratches chosen there (`Call.hoRt`): see the module's docstring. -/
structure Call.HoHead (c : Call) (Sd : Nat) (d : MachineData) : Prop where
  rest : VtableSlotAt d.dmem c.a.sink.vtable vtableCall c.a.sink.entry ∧ c.j.Inv d.dmem ∧
    ∀ b ∈ c.H d.dmem, ∀ i < b.2, ¬ InRegions c.hoArgs.rs (b.1 + BitVec.ofNat 64 i)
  ready : c.hoArgs.Ready ⟨0, c.hoArgs.held / 2 ^ c.hoArgs.lr, 0⟩ d.dmem
  heapOff : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q →
    ¬ scratchRet c.m0 c.S q ∧ q ≠ c.itA ∧ ¬ c.Rd0 q
  heapArg : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q → ¬ c.ArgR q
  pub : ∀ w0 (d' : DataMem), (∀ q, (¬ hoK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared (c.hoRt d).2 d.dmem q) ∨
      (InRange (c.kctx w0).base hoK.fsz q ∧ ¬ DispW hoK (c.kctx w0) d q) → d'.get? q = d.dmem.get? q) →
    Kept d.dmem d' →
    c.hoPre d' ∧ c.j.Inv d' ∧ AllReady c.T c.hoJob 0 c.hoReady d' ∧
      JobHeap (c.hoRt d).1 c.T c.sc.tbs c.sc.off (c.hoRt d).2 c.H d' ∧
      ∀ b ∈ c.H d', ∀ p, InRange b.1 b.2 p → ¬ hoK.Stk (c.kctx w0) p

omit [Host] in
/-- The hand-over's site's vtable is one of `transform`'s. -/
theorem hoK_vt : (hoK.vt, hoK.tramp) ∈ transformVtables :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

omit [Host] in
/-- The pool's counter is among the pool's bytes. -/
theorem cnt_pool [Kraken.Labels] {p q : BitVec 64} (hq : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  unfold InRange at hq ⊢
  unfold poolCounter at hq
  unfold poolBytes
  have : (q - p).toNat = (q - (p + BitVec.ofNat 64 128)).toNat + 128 := by bv_omega
  omega

/-- **The job's bytes at the head** (`drainInLin_of_head`'s `hJ`): off the shared bytes, and off the call's stack
and the runtime's state (the sink's bytes, the call slot, the window), or in the kit's frame from its `16` (the
captures). -/
theorem Call.ho_jobBytes (h : Pre c) (hS : fsz + 8 ≤ c.S) (hs4 : c.SlotR4) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) {w0 : Nat}
    (hI : HeadInv hoK (c.kctx w0) σc lines d) :
    ∀ p, c.hoArgs.Jc p → ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      ((¬ hoK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < hoK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := by
  have frm : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 632 → ∀ {p}, InRange (c.tpB + BitVec.ofNat 64 o) n p →
      ¬ (c.kctx w0).X.Shared lines d.dmem p ∧ ((¬ hoK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < hoK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := fun h8 hon _ hin ↦ by
    obtain ⟨o', h1, h2, rfl⟩ := h.frameByte hon hin
    have he : c.tpB + BitVec.ofNat 64 o' = (c.kctx w0).base + BitVec.ofNat 64 (o' + 8) :=
      (kbase_off (fun _ ↦ c.tpB) o').symm
    rw [he]
    exact ⟨hI.stackX _ (hI.fr.frame_stack (by show o' + 8 < 640; omega)),
      .inr ⟨o' + 8, by omega, by show o' + 8 < 640; omega, rfl⟩⟩
  have safe : ∀ {p}, c.ArgSafe p → c.hoArgs.Jc p → ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      ((¬ hoK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < hoK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := fun hs hp ↦
    ⟨hs.notShared hd w0, .inl ⟨hs.notStk hS rfl w0, c.ho_offRt h hs4 hd _ hp⟩⟩
  intro p hp
  rcases hp with ⟨r, hr, hin⟩ | hJ
  · simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frm (o := 176) (n := 8) (by decide) (by decide) hin
    · exact frm (o := 88) (n := 16) (by decide) (by decide) hin
    · exact frm (o := 296) (n := 8) (by decide) (by decide) hin
    · exact frm (o := 216) (n := 24) (by decide) (by decide) hin
    · exact frm (o := 328) (n := 32) (by decide) (by decide) hin
    · exact frm (o := 128) (n := 8) (by decide) (by decide) hin
    · exact frm (o := 152) (n := 1) (by decide) (by decide) hin
    · exact safe (hs4.argSafe h hin) (.inl ⟨_, by simp [HandOver.HoArgs.rs], hin⟩)
    · exact safe (h.argSafe (.inl hin)) (.inl ⟨_, by simp [HandOver.HoArgs.rs], hin⟩)
  · obtain ⟨n1, n2⟩ := c.J_kit h hS hd w0 hJ
    exact ⟨n2, .inl ⟨n1, c.ho_offRt h hs4 hd _ (.inr hJ)⟩⟩

/-- **What the runtime could change after the dispatches so far is outer memory** of the cuts. -/
theorem Call.DoneAt.rt_out (h : Pre c) {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hd : c.DoneAt bs σc lines d) {q : BitVec 64} (hq : RtMem σc c.T lines d.dmem q) : c.Out q := fun hr ↦ by
  obtain ⟨hown, hscr, hmap⟩ := h.regs_safe hr
  rcases hd.rtMem hq with h1 | h1 | ⟨i, hi, h1⟩
  · exact hown h1
  · exact not_isNone_of_isSome hmap h1
  · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **The hand-over's dispatch's head, for either of `drain`'s routes**: the kit's facts (`KitInP`) at `c1231` with
the caller's facts `Call.HoHd`, from the fact there, for `drain`'s precondition beyond `DrainPre` `PreD`, given
`drain`'s contract at the head (`hdr`: from `DrainPre` and `PreD` to the site's facts `Call.hoValK`, for an output
off the kit's stack and the shared bytes) and `PreD` at `drain`'s entry (`hpd`). -/
theorem Call.ho_hinG {k Sd Sw : Nat} (h : Pre c) {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hw : FutexWakeSpec Sw) (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHead : ∀ g st, At2 k c.mR fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data)
    (hdr : ∀ g st w0, At2 k c.mR fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      c.plan.fusesRows = false → c.DoneAt [] (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      (∀ q, c.hoBfD st.data q → ¬ hoK.Stk (c.kctx w0) q ∧
        ¬ (c.kctx w0).X.Shared (c.hoRt st.data).2 st.data.dmem q) →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre Sd c.T c.hoJob c.cell 0 w0 m ∧ PreD (c.hoRt st.data).1 (c.hoRt st.data).2 m)
        (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
          (c.hoBfD st.data) c.rt (c.hoRt st.data).1 c.T c.sc.tbs c.sc.off (c.hoRt st.data).2 c.hoValK m m'))
    (hpd : ∀ g st w0 st', At2 k c.mR fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      HeadInv hoK (c.kctx w0) (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      c.DoneAt [] (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' → PreD (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.mR fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) :
    KitInP hoK k c.Out (c.hoBfD st.data) c.hoValK PreD g (g 8) c.rt c.tpX c.HoHd st.data := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, hmem⟩ := hA.p
  have hho' : c.HoAt g := hb.seg.2.2.2.1 rfl
  have hnf : c.plan.fusesRows = false := hho'.2.2.2.2.2.2.2.1
  rw [c.memAt_eq (i := 1231) (by decide)] at hmem
  obtain ⟨pool, f, z, -, σ', l', hdn', hJH', hit, hwf, hro, -⟩ := hmem.2 hnf
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  set σc := (c.hoRt st.data).1 with hσc
  set lines := (c.hoRt st.data).2 with hlines
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hD := hdn.choose_spec.1
  obtain ⟨w0, hw0, hlt⟩ : ∃ w0, WordAt st.data.dmem c.cell 8 w0 ∧ w0 < c.T := ⟨0, hD.2.2.1.1.2.2.1, h.T_pos⟩
  have hI : HeadInv hoK (c.kctx w0) σc lines st.data := h.headInv hS rfl hoK_vt hdn hit hro hw0 hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  have hH := hHead g st hA
  have hbf := c.hoBf_kit h hS hdn hJH hH.heapOff w0
  have hBfR := c.hoBf_argR h hJA hFA (σc := σc) (lines := lines) hH.heapArg
  have hn : (g 31).toNat = c.hoN := by
    obtain ⟨-, -, -, -, -, -, w146, -, w31, -⟩ := hho'
    rw [w31, w146]
    rfl
  have hnLt : c.hoN < 2 ^ 64 := hn ▸ (g 31).isLt
  have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by rw [hkS]; omega
  refine ⟨c.kctx w0, σc, lines, c.hoN, Sd, Sw, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt, hSd', by rw [hkS]; omega, hw, hbf,
    hdr g st w0 hA hnf hdn hbf, fun st' hA' ↦ hpd g st w0 st' hA hI hdn hA',
    c.kit_covR h hS rfl (by decide) hdn hI hbf hBfR h17, fun _ hq ↦ hdn.rt_out h hq, c.kit_keepR h hS rfl (by decide) hdn hI hbf hBfR h8⟩,
    h, ⟨w0, rfl⟩, rfl, hdn, hJH, hH.rest, hH.ready⟩
  · -- `IN_TASK`'s address: RAX (the dispatcher's block) plus `IN_TASK@DTPOFF`
    show (Sym.bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)).eval _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (hoK.headEnv (c.kctx w0) st.data).regs .rax = st.data.regs.get64 .rax from rfl,
      hA.m.regs .rax _ rfl]
    show g 30 + _ = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
    rw [hho'.2.2.2.2.2.2.2.2.2]
    rfl
  · -- the count: R14, the window's rows by `2^log_rows`
    show st.data.regs.get64 .r14 = _
    rw [hA.m.regs .r14 _ rfl]
    exact (ofNat_eq_of_toNat hn).symm

end

end

end ProverX64V3Clmul.Ntt.Transform
