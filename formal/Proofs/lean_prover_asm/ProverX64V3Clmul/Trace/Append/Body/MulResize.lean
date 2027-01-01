module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulMal
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The `MUL` table's resize, in the body's form (x86-64)

**`mul_resize`**: from the resize's start (`RStart`, `.LBB507_114`, directive 0 of `mulTab.seg`), with the body's start facts
(`RHyp`, `RFacts`, `RInit`), under `malloc`'s and `do_reserve_and_handle`'s contracts, `RowSet::append` resizes the `MUL` table's
chunks and reaches `MRszEnd`: with a chunk the copy's start `CStart mulCuts` (`.LBB507_122`, 55), with none the job (203), R12
in both the frame's word at `F + 8` (`X.tls`); or an allocation fails, a stop. The pieces:

- `tab_rsz_head`: the chunk count against the table's (all five leaves of `mulTab_rszOk.rsz`): fewer ruled out; none or as many,
  the length stored again, to `MRszEnd`; more with room, to the setup (`MR72`, 17); more without room, to the reserve (`MRsv`);
- `tab_rsv`: `do_reserve_and_handle` (`mulTab.rsv`, `.LBB507_191`; walks `mulTab_rszOk.rsv`, `.rsvPost`), the body's `AState` by
  `AState.of_reserve`, back at the setup (`MR72`, `.LBB507_116`), or a stop;
- `tab_r72` and `tab_mal_loop` (`MulMal`): the setup and the allocation loop, to `CStart mulCuts`.

R12: the entry's leaves to the job and to the copy load it from `F + 8` (`.LBB507_121`); the reserve's return writes it (the
table's length, `MR72`), and the setup reloads it from `F + 8` (`tab_r72`); the allocation loop keeps it (`mal_loopR`).

The proofs (`tab_rsz_head`, `tab_rsv`, `tab_r72_done`, `tab_resize`) hold for a table's code `T` at a layout `Y`
(`RszAs`: the registers' renamings, the directives); `tab_resize` is `tab_resizeR` for a table with no register renamed
(`Tab.RszOk`, `MalOk`); `mul_resize` is `tab_resize` for `mulTab`. They are `xrsz_head`'s and `xrsv_spec`'s; the walks
are the main branch's.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

section
variable [Host]

/-- At the reserve's call (`.LBB507_191`, `mulTab.lRsv`): as `XRsv`, and RDI the header (set before the call, unlike `XOR`'s). -/
@[expose] public def MRsv (Y : RszLay) (T : Tab) (X : RCtx) (st : MachineState) : Prop :=
  st.pc = Kraken.label! T.lRsv ∧ X.hc0.cap.toNat < chunksOf X.E ∧ reg (Y.r.view st.data) .rsp = X.F ∧
    st.data.df = false ∧ st.data.dmem = X.d0 ∧ reg (Y.r.view st.data) .rbx = X.sf ∧
    reg (Y.r.view st.data) .r12 = BitVec.ofNat 64 X.c0 ∧ reg (Y.r.view st.data) .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0) ∧
    reg (Y.r.view st.data) .rdi = X.hb

/-- **The `MUL` table's resize's end**: `end`'s chunks in the buffer, the header's length theirs, the runtime at its state `σ`;
R12 the frame's word at `F + 8`.
With a chunk, at the copy's start (directive 55, `Y.cc.dst`), RBP the buffer, R13 the chunks' count; with none, at the job (203,
`Y.cc.job`), RAX the dangling pointer `8`, R13 `0`. The registers are read through the layout's renaming `Y.c`. -/
@[expose] public def MRszEnd (Y : RszLay) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  ∃ σ hc cp, AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg (Y.c.view st.data) .rsp = X.F ∧
    st.data.df = false ∧ (Y.tls = true → reg (Y.c.view st.data) .r12 = X.tls) ∧
    ((st.pc = Host.addrOf (k + Y.cc.dst) ∧ 0 < chunksOf X.E ∧ reg (Y.c.view st.data) .rbp = hc.ptr ∧
        reg (Y.c.view st.data) .r13 = BitVec.ofNat 64 (chunksOf X.E)) ∨
      (st.pc = Host.addrOf (k + Y.cc.job) ∧ chunksOf X.E = 0 ∧ reg (Y.c.view st.data) .rax = BitVec.ofNat 64 8 ∧
        reg (Y.c.view st.data) .r13 = BitVec.ofNat 64 0))

end

public section

variable [Host]

/-- **`MUL`'s resize's entry**: the chunk count against the table's. -/
theorem tab_rsz_head {T : Tab} {Y : RszLay} (hR : RszAs T Y) {k : Nat} (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X)
    (hi : RInit rt S m0 K X X.d0) {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MR72 Y k rt S m0 K X st' ∨ MRsv Y T X st' ∨
      MRszEnd Y k rt S m0 K X st') st := by
  obtain ⟨hpc, hrsp, hdf, hd0⟩ := h
  have hF := hy.frame
  have hgm := hi.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  have hc064 : X.c0 < 2 ^ 64 := lt_of_wordAt hi.len
  have hcap64 := X.hc0.cap.isLt
  have hc0C := hx.c0le
  have hc0cap := hi.c0cap
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (frame_low hF hi')).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
    inRange_off0 hi' (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩,
      ⟨fun i hi' ↦ by
        show (st.data.dmem.get? _).isSome = true; rw [hd0]; exact (hi.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩,
      ⟨by show Mapped st.data.dmem _ 8; rw [hd0]; exact hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.got _ (by simp [runtimeSyms]) i hi'
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi' ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi'
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
      · exact frame_apart hF (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hw : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt X.d0 (slot X.F o) 8 v → env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun _ hw' ↦ frame_load rfl rfl (by rw [show env.mem0 = X.d0 from hd0]; exact hw')
  have hEv : env.load 0 24 8 = BitVec.ofNat 64 X.E := hw (o := 16) (by omega) hx.wend
  have hsfv : env.load 0 88 8 = X.sf := by rw [hw (o := 80) (by omega) hx.wsf, ofNat_toNat']
  have htls : env.load 0 16 8 = X.tls := (hw (o := 8) (by omega) hx.wtls).trans (ofNat_toNat' _)
  have hb1 : env.base 1 = X.hb := rfl
  have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
  have hc0v : env.load 1 16 8 = BitVec.ofNat 64 X.c0 :=
    eval_load (by rw [hb1, e80, show env.mem0 = X.d0 from hd0]; exact hi.len)
  have hcapv : env.load 1 0 8 = BitVec.ofNat 64 X.hc0.cap.toNat :=
    eval_load (by rw [hb1, add_ofNat_zero, show env.mem0 = X.d0 from hd0]; exact hi.vec.1)
  have hptrv : env.load 1 8 8 = X.hc0.ptr := by
    rw [eval_load (by rw [hb1, show env.mem0 = X.d0 from hd0]; exact hi.vec.2), ofNat_toNat']
  have hCs : symC.eval env = BitVec.ofNat 64 C := symC_eval hE64 hEv
  have hR15 : (Sym.bin .sub .W64 symC (.load 1 16 8)).eval env = BitVec.ofNat 64 (C - X.c0) := by
    show BinOp.apply .sub .W64 (symC.eval env) (env.load 1 16 8) = _
    rw [hCs, hc0v, sub_ofNat_apply hc0C hC64]
  have c_eq : (SBool.cmp .eq .W64 (.load 1 16 8) symC).eval env = decide (X.c0 = C) := by
    show CmpOp.apply .eq .W64 (env.load 1 16 8) (symC.eval env) = _
    rw [hCs, hc0v, eq_apply hc064 hC64]
  have c_or : ((SBool.cmp .ult .W64 symC (.load 1 16 8)).or (SBool.cmp .eq .W64 symC (.load 1 16 8))).eval env =
      decide (C ≤ X.c0) := by
    show (CmpOp.apply .ult .W64 (symC.eval env) (env.load 1 16 8) ||
      CmpOp.apply .eq .W64 (symC.eval env) (env.load 1 16 8)) = _
    rw [hCs, hc0v, ult_apply hC64 hc064, eq_apply hC64 hc064]
    by_cases h1 : C < X.c0 <;> by_cases h2 : C = X.c0 <;> simp [h1, h2] <;> omega
  have c_ja : ((SBool.cmp .ult .W64 (.bin .sub .W64 symC (.load 1 16 8))
      (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 symC (.load 1 16 8))
        (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))).not).eval env =
      decide (X.hc0.cap.toNat - X.c0 < C - X.c0) := by
    show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8)) &&
      !CmpOp.apply .eq .W64 ((Sym.bin .sub .W64 symC (.load 1 16 8)).eval env)
      (BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8))) = _
    rw [hR15, hcapv, hc0v, sub_ofNat_apply hc0cap hcap64, ult_apply (by omega) (by omega),
      eq_apply (by omega) (by omega)]
    by_cases h1 : C - X.c0 < X.hc0.cap.toNat - X.c0 <;> by_cases h2 : C - X.c0 = X.hc0.cap.toNat - X.c0 <;>
      simp [h1, h2] <;> omega
  have c_zero : (SBool.cmp .eq .W64 (.bin .and .W64 symC symC) (.lit 0)).eval env = decide (C = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (symC.eval env) (symC.eval env)) (BitVec.ofNat 64 0) = _
    rw [hCs, and_self_apply, eq_apply hC64 (by decide)]
  have hm0 : Match env (rszS T.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 88 8 = X.hb + BitVec.ofInt 64 (-(T.H : Int))
      rw [hsfv]
      exact (sf_of_hb0 hx.hbT).symm
  -- The equal case: the length stored again.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      (∀ i < 16, findWrite 1 i S'.mem = none) → (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (symC, i)) →
      C ≤ X.hc0.cap.toNat → AState rt S m0 K X X.σ0 X.hc0 X.cp0 X.c0 C d.dmem := by
    intro S' d hm hwi hn hw16 hCcap
    have hs := hi.astate hx hCcap
    have hnw := hy.hdrNw
    unfold NoWrap at hnw
    refine hs.setLen hy (hd0 ▸ hm.kept_ro hwf) (fun q hq ↦ ?_) ?_
    · by_cases hin : InRange (X.hb) 24 q
      · have hi16 : (q - (X.hb)).toNat < 16 := by
          have h1 := hin
          rw [inRange_iff (by omega)] at h1
          unfold InRange at hin
          refine Classical.byContradiction fun hc ↦ hq ?_
          rw [inRange_iff (by rw [← e80, toNat_add_ofNat (X.hb) 16 (by omega)]; omega), ← e80,
            toNat_add_ofNat (X.hb) 16 (by omega)]
          rw [BitVec.toNat_sub] at hc hin
          omega
        have := hm.mem 1 _ 24 rfl _ (show (q - (X.hb)).toNat < 24 by omega)
        unfold memByte at this
        rw [hn _ hi16, ← addr_of_sub] at this
        rw [this]
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
      · rw [get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin' ↦ by
          rw [List.mem_singleton] at hr; subst hr; cases hb; exact hin hin']
        exact congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0
    · have := wordAt_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 16) (by omega) hw16)
      rwa [e80, hCs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64] at this
  refine hR.rsz hp hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- Fewer chunks: ruled out.
    rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    omega
  · -- No chunk: the length stored again, to the job.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -, hc3, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_zero] at hc1
    rw [c_or] at hc3
    simp only [decide_eq_true_eq] at hc1 hc3
    have hs := post hm' (show writesIn [1] rszB.L1.S = true by leaf_decide)
      (show ∀ i < 16, findWrite 1 i rszB.L1.S.mem = none by leaf_decide)
      (show ∀ i < 8, findWrite 1 (16 + i) rszB.L1.S.mem = some (symC, i) by leaf_decide) (by omega)
    have e0 : X.c0 = C := by omega
    rw [e0] at hs
    exact .done _ (.inr (.inr ⟨X.σ0, X.hc0, X.cp0, hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf,
      fun hb ↦ (hm'.regs .r12 (.load 0 16 8) (by rw [hb]; rfl)).trans htls,
        .inr ⟨rfl, hc1, hm'.regs .rax _ rfl, (hm'.regs .r13 _ rfl).trans (hCs.trans (by rw [hc1]))⟩⟩))
  · -- As many chunks: the length stored again, to the copy.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -, hc3, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_zero] at hc1
    rw [c_or] at hc3
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc3
    have hs := post hm' (show writesIn [1] rszB.L2.S = true by leaf_decide)
      (show ∀ i < 16, findWrite 1 i rszB.L2.S.mem = none by leaf_decide)
      (show ∀ i < 8, findWrite 1 (16 + i) rszB.L2.S.mem = some (symC, i) by leaf_decide) (by omega)
    have e0 : X.c0 = C := by omega
    rw [e0] at hs
    exact .done _ (.inr (.inr ⟨X.σ0, X.hc0, X.cp0, hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf,
      fun hb ↦ (hm'.regs .r12 (.load 0 16 8) (by rw [hb]; rfl)).trans htls,
        .inl ⟨rfl, by omega, (hm'.regs .rbp _ rfl).trans hptrv, (hm'.regs .r13 _ rfl).trans hCs⟩⟩))
  · -- More chunks, no room: the reserve.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_ja] at hc1
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inr (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, hdm.trans hd0, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r12 _ rfl).trans hc0v,
      (hm'.regs .r15 _ rfl).trans hR15, (hm'.regs .rdi _ rfl).trans ?_⟩))
    show BinOp.apply .add .W64 (env.load 0 88 8) (BitVec.ofNat 64 T.H) = _
    rw [hsfv, add_apply, hx.hbT]
  · -- More chunks, room: to the allocation's setup.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [c_ja] at hc1
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not] at hc1 hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine .done _ (.inl ⟨rfl, by omega, X.σ0, X.hc0, ?_, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r12 _ rfl).trans hc0v,
      (hm'.regs .r15 _ rfl).trans hR15⟩)
    rw [hdm, hd0]
    exact hi.astate hx (by omega)

/-- **`MUL`'s reserve** (`.LBB507_191`): `do_reserve_and_handle` on the chunks' `Vec` for `end`'s chunks, then back to
`.LBB507_116` with room, or a stop. -/
theorem tab_rsv {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {Y : RszLay} (hR : RszAs T Y) {k k2 : Nat} (hp : Placed T.seg k)
    (hp2 : Placed T.rsv k2) {rt : Runtime} {S : Nat} (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : MRsv Y T X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MR72 Y k rt S m0 K X st' ∨ Stp st') st := by
  obtain ⟨hpc, hlt, hrsp, hdf, hd0, hrbx, hr12, hr15, hrdi⟩ := h
  have hroom := hlt
  replace hlt : X.c0 < chunksOf X.E := Nat.lt_of_le_of_lt hi.c0cap hlt
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  let env : Env := Env.ofMachine (Y.r.view st.data) [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k2 + 7)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (frame_low hF hi')).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS (Y.r.view st.data) := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg (Y.r.view st.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k2 + 0) := hpc.trans (hp2.label hR.lRsv)
  refine hR.rsv hp2 hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  replace hret1 : retOf d1 = Host.addrOf (k2 + 7) := (Y.r.view_retOf d1).symm.trans hret1
  have hpc1' : pc1 = Kraken.label! coreReserveSym := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (Y.r.view_rsp d1).symm.trans <| (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hfr1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = X.d0.get? q := fun q hq ↦
    (push_only hF hm1 hwf rfl rfl (by dsimp only; decide) q hq).trans (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0)
  have hi1 : RInit rt S m0 K X d1.dmem :=
    hi.of_low hy (hd0 ▸ hm1.kept hwf) fun q hq ↦ hfr1 q (.inl hq)
  -- The header is the `RowSet`'s start, which RBX holds.
  have hrdi1 : reg d1 .rdi = X.hb := by
    exact (hR.abiR.view_reg d1 (r := .rdi) rfl).symm.trans ((hm1.regs .rdi (.reg .rdi) rfl).trans hrdi)
  have hrsi1 : (reg d1 .rsi).toNat = X.c0 := by
    rw [show reg d1 .rsi = reg (Y.r.view st.data) .r12 from
      (hR.abiR.view_reg d1 (r := .rsi) rfl).symm.trans (hm1.regs .rsi _ rfl), hr12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_wordAt hi.len)]
  have hrdx1 : (reg d1 .rdx).toNat = C - X.c0 := by
    rw [show reg d1 .rdx = reg (Y.r.view st.data) .r15 from
      (hR.abiR.view_reg d1 (r := .rdx) rfl).symm.trans (hm1.regs .rdx _ rfl), hr15, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  -- The reserve's precondition.
  have hcap := hi1.cap63
  have hnw := hy.hdrNw
  unfold NoWrap at hnw
  have hs := hF.stack_toNat
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hblk : ∀ b ∈ X.hc0.block 24, ∀ i < b.2, InLive X.σ0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi' ↦
    inLive_of_block hi1.live ⟨b, hb, inRange_off0 hi' (by rw [mem_block24 hb]; dsimp only; omega)⟩
  have hbpos : ∀ b ∈ X.hc0.block 24, 0 < b.2 := fun b hb ↦ by
    have e := mem_block24 hb
    unfold VecHdr.block at hb
    split at hb
    · cases hb
    · rw [e]; have := cap_pos ‹_›; show 0 < 24 * X.hc0.cap.toNat; omega
  have hsr : stackRegion d1 S = (X.F - 8#64 - BitVec.ofNat 64 S, S + 8) := by
    unfold stackRegion; rw [hrsp1]
  have hpre : ReservePreFor 24 8 true rt S X.σ0 X.hc0 d1 := by
    refine ⟨.of_push hy.frame.al hrsp1 hdf1, hi1.rs.rtPre hy hrsp1, by rw [hrdi1]; exact hi1.vec, by rw [hrsi1]; exact hi1.c0cap,
      hi1.live, fun _ ↦ ⟨by
        have e : reg d1 .rcx = BitVec.ofNat 64 8 :=
          (hR.abiR.view_reg d1 (r := .rcx) rfl).symm.trans (hm1.regs .rcx (.lit 8) rfl)
        rw [e]; rfl, by
        have e : reg d1 .r8 = BitVec.ofNat 64 24 :=
          (hR.abiR.view_reg d1 (r := .r8) rfl).symm.trans (hm1.regs .r8 (.lit 24) rfl)
        rw [e]; rfl⟩,
      ?_, fun q hq ↦ ?_, fun l hl i hi' hin ↦ ?_⟩
    · rw [hsr, hrdi1]
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · unfold NoWrap; dsimp only; omega
        · unfold NoWrap; dsimp only; rw [hs]; omega
        · exact (hi1.live r hr).2.2
      · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact apart_of_not_inRange (by omega) (by omega) fun i hi' hin ↦
              hy.hdrLow _ (hdr_of_vec hin) (stack_low hF (inRange_off0 hi' (by omega)))
          · exact apart_of_not_inRange (by omega) (hbpos b hb) fun i hi' hin ↦
              (hi1.rs.hdrOk _ (hdr_of_vec hin)).2.2 (hblk b hb i hi')
        · intro b hb
          exact apart_of_not_inRange (show 0 < S + 8 by omega) (hbpos b hb) fun i hi' hin ↦
            (hi1.rs.lowOk _ (stack_low hF hin)).2.2 (hblk b hb i hi')
        · unfold VecHdr.block
          split
          · exact List.Pairwise.nil
          · exact List.pairwise_singleton _ _
    · obtain ⟨r, hr, hin⟩ := hq
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi1] at hin
      exact (hi1.rs.hdrOk q (hdr_of_vec hin)).2.1
    · rw [hrdi1] at hin
      exact hy.gotHdr l hl i hi' (by unfold InRange at *; omega)
  refine Eventually.bind (hres X.σ0 X.hc0 d1 hpre (by rw [hrsi1, hrdx1]; omega)
    (by rw [hrsi1, hrdx1]; unfold chunksOf at hC; omega)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  · obtain ⟨σ', hc', hs2, hdf2, hsv⟩ :=
      AState.of_reserve hi1 hy (hd0 ▸ hm1.kept hwf) hfr1 hrsp1 hrdi1 hrsi1 hrdx1 hx (by omega) hpost
    have hrsp2' : reg (Y.r.view st2.data) .rsp = X.F := by
      rw [Y.r.view_rsp]
      show rspOf st2.data = X.F
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    have hk : ∀ r ∈ [Reg64.rbx, .r15], reg (Y.r.view st2.data) r = reg (Y.r.view st.data) r := fun r hr ↦
      (hR.abiR.view_saved hsv (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl)).trans (hm1.regs r (.reg r) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl))
    have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
      inRange_off0 hi' (by decide)
    let env2 : Env := Env.ofMachine (Y.r.view st2.data) [(X.F - 8#64, 176), (X.hb, 24)]
    have hwf2 : env2.WF := by
      refine Env.wf_of ⟨⟨fun i hi' ↦ (hs2.rs.lowOk _ (frame_low hF hi')).1, hF.noWrap⟩,
        ⟨fun i hi' ↦ (hs2.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩, trivial⟩ ?_
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact frame_apart hF (by simp) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
    have hm2 : Match env2 (rsvPostS T.H) (Y.r.view st2.data) := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg (Y.r.view st2.data) .rsp = X.F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      · show reg (Y.r.view st2.data) .rbx = X.hb + BitVec.ofInt 64 (-(T.H : Int))
        rw [hk .rbx (by simp), hrbx]
        exact (sf_of_hb0 hx.hbT).symm
    have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
    refine hR.rsvPost hp2 hwf2.toWFRo ⟨trivial, trivial⟩ (hpc2.trans hret1) hm2 ⟨?_, trivial⟩
    rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
    have hpc3' : pc3 = Host.addrOf (k + Y.iAl) := hpc3.trans (hp.label hR.lAlloc)
    subst hpc3'
    have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
    refine .done _ (.inl ⟨rfl, hlt, σ', hc', hdm ▸ hs2, (hm3.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm3.df.trans hdf2, (hm3.regs .rbx _ rfl).trans ((hk .rbx (by simp)).trans hrbx), ?_,
      (hm3.regs .r15 _ rfl).trans ((hk .r15 (by simp)).trans hr15)⟩)
    refine (hm3.regs .r12 _ rfl).trans ?_
    exact eval_load (by rw [show env2.base 1 = X.hb from rfl, e80]; exact hs2.len)
  · exact .done _ (.inr hstop)

/-- From the setup (`.LBB507_116`): the allocation loop, to the copy's start, or a stop. -/
theorem tab_r72_done {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {Y : RszLay} (hR : RszAs T Y) (hfail : FailStops Stp T) {k : Nat} (hp : Placed T.seg k) {rt : Runtime}
    {S : Nat} (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts T X) {st : MachineState} (h : MR72 Y k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MRszEnd Y k rt S m0 K X st' ∨ Stp st') st :=
  Eventually.bind (tab_r72 hR hp hy hx h) fun _ h1 ↦
    (tab_mal_loop (Stp := Stp) hR hfail hp hmal hy hx h1.1 rfl).mono fun _ h2 ↦ h2.imp_left fun
      ⟨⟨hpc, σ, hc, cp, hs, g1, g2, g3, g4⟩, hr⟩ ↦
        ⟨σ, hc, cp, hs, g1, g2, fun hb ↦ hr.trans (h1.2 hb), .inl ⟨hpc, by have := h1.1.2.2.1; omega, g3, g4⟩⟩

/-- **A table's chunks resized**, from the resize's start (`RStart`), its code at the layout `Y` (`RszAs`): to `MRszEnd` (with a
chunk the copy's start, with none the job), or to a stop entry (an allocation fails). -/
theorem tab_resizeR {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {Y : RszLay} (hR : RszAs T Y) (hfail : FailStops Stp T) {k k2 : Nat} (hp : Placed T.seg k)
    (hp2 : Placed T.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MRszEnd Y k rt S m0 K X st' ∨ Stp st') st := by
  refine Eventually.bind (tab_rsz_head hR hp hy hx hi h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact tab_r72_done (Stp := Stp) hR hfail hp hmal hy hx h1
  · refine Eventually.bind (tab_rsv (Stp := Stp) hR hp hp2 hres hy hx hi h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact tab_r72_done (Stp := Stp) hR hfail hp hmal hy hx h2
    · exact .done _ (.inr h2)
  · exact .done _ (.inl h1)

/-- `tab_resizeR` for a table with no register renamed (`Tab.RszOk`, `MalOk`). -/
theorem tab_resize {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} (hR : T.RszOk) (hM : MalOk T) {k k1 k2 : Nat} (hp : Placed T.seg k) (hp1 : Placed T.fail k1)
    (hp2 : Placed T.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MRszEnd mulLayR k rt S m0 K X st' ∨ Stp st') st :=
  tab_resizeR (Stp := Stp) (hR.as hM) (hR.failStops (Stp := Stp) hp1) hp hp2 hmal hres hy hx hi h

/-- **The `MUL` table's chunks resized** (`tab_resize` at the `MUL` table's code). -/
theorem mul_resize {Stp : MachineState → Prop} [AllocEnds Stp] {k k1 k2 : Nat} (hp : Placed mulTab.seg k) (hp1 : Placed mulTab.fail k1)
    (hp2 : Placed mulTab.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts mulTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MRszEnd mulLayR k rt S m0 K X st' ∨ Stp st') st :=
  tab_resize (Stp := Stp) mulTab_rszOk mulMalOk hp hp1 hp2 hmal hres hy hx hi h

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_rsz_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_rsv
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_resizeR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_resize
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_resize
