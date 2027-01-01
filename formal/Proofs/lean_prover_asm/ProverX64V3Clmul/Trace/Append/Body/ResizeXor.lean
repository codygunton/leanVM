module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MalCommon
public import ProverX64V3Clmul.Trace.Append.Body.ResizeSeg
public meta import ProverX64V3Clmul.Trace.Append.Body.ResizeSeg
public import ProverX64V3Clmul.Trace.Append.States
public meta import ProverX64V3Clmul.Trace.Append.States
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The `XOR` table's resize in `RowSet::append`'s body (x86-64)

From the tasks' end (`.LBB507_9`), the code resizes the table's chunks to `end.div_ceil(2^14)`:

- `xrsz_head`: the chunk count, to the setup (`.LBB507_11`, directive 16), to the reserve (`.LBB507_83`) or, with as many chunks
  as before, the length stored again, to `.LBB507_16` (44); fewer is ruled out;
- `xrsv_spec`: `do_reserve_and_handle`, back to `.LBB507_11`. The old buffer may be unmapped from here on;
- `xr72_spec`, `xmal_step`, `xmal_loop`: the allocation loop (`.LBB507_12`, 24), a `malloc` for each new chunk, to `.LBB507_16`
  (`mal_step_gen`, `mal_loop_gen` at the `XOR` table's directives, on `wXMal`, `wXMalPost`, `wXFail`);
- `xtest_spec`: with no chunk, to the job (195); else to the copy of the chunks' pointers (47).

**`xresize_spec`**: from the start (`RStart`), under `malloc`'s and `do_reserve_and_handle`'s contracts, the machine reaches
`XRszEnd`, or a stop. The copy itself is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The walks -/

/-- The resize's cuts: the setup, the loop, `.LBB507_16`, the copy, the drop (ruled out), the job. -/
def cutsX : List Nat := [16, 24, 44, 47, 72, 195]

set_option Elab.async false

sym_walk wXRsz := run xorTab.seg (jumpTable xorTab.seg) cutsX 0 (rszS xorTab.H)
sym_walk wXR72 := run xorTab.seg (jumpTable xorTab.seg) cutsX 16 (rsz72S xorTab.H)
sym_walk wXMal := run xorTab.seg (jumpTable xorTab.seg) cutsX 24 malS
sym_walk wXMalPost := run xorTab.seg (jumpTable xorTab.seg) cutsX 27 (malPostS xorTab.H)
sym_walk wXTest := run xorTab.seg (jumpTable xorTab.seg) cutsX 44 frS
sym_walk wXRsv := run xorTab.rsv (jumpTable xorTab.rsv) [] 0 frS
sym_walk wXRsvPost := run xorTab.rsv (jumpTable xorTab.rsv) [] 7 (rsvPostS xorTab.H)
sym_walk wXFailW := run xorTab.fail (jumpTable xorTab.fail) [] 0 frS
theorem wXFail : run xorTab.fail (jumpTable xorTab.fail) [] 0 frS = some (failL xorTab) := wXFailW.trans rfl

/-! ## The states -/

section
variable [Host]

/-- After the reserve or with room (`.LBB507_11`): as `R72`. -/
def XR72 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 16) ∧ X.c0 < chunksOf X.E ∧ ∃ σ hc,
    AState rt S m0 K X σ hc X.cp0 X.c0 X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .rbx = X.sf ∧ reg st.data .r12 = BitVec.ofNat 64 X.c0 ∧
    reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0)

/-- The allocation loop's head (`.LBB507_12`): as `MLoop`, but R12. -/
def XMLoop (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 24) ∧ X.c0 ≤ j ∧ j < chunksOf X.E ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp j X.c0 st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .rbx = centry hc.ptr j + 16#64 ∧
    reg st.data .r13 = BitVec.ofNat 64 j ∧ reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - j) ∧
    reg st.data .r14 = (Kraken.label! "malloc").toBitVec ∧ reg st.data .rbp = hc.ptr

/-- `.LBB507_16` (directive 44): `end`'s chunks, the header's length theirs; RBP the buffer, R13 the
chunks. -/
def XTest (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 44) ∧ ∃ σ hc cp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ reg st.data .rbp = hc.ptr ∧ reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E)

/-- At the reserve's call (`.LBB507_83`): as `RRsv`, but RDI. -/
def XRsv (X : RCtx) (st : MachineState) : Prop :=
  st.pc = Kraken.label! xorTab.lRsv ∧ X.hc0.cap.toNat < chunksOf X.E ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧ st.data.dmem = X.d0 ∧ reg st.data .rbx = X.sf ∧
    reg st.data .r12 = BitVec.ofNat 64 X.c0 ∧ reg st.data .r15 = BitVec.ofNat 64 (chunksOf X.E - X.c0)

/-- **The resize's end**: `end`'s chunks in the buffer, the header's length theirs, the runtime at its real state `σ`. With a
chunk, at the copy of their pointers (directive 47), RBP the buffer, R13 the chunks' count; with none, at the job (195), RAX the
dangling pointer `8`, R13 `0`. -/
def XRszEnd (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (st : MachineState) : Prop :=
  ∃ σ hc cp, AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ reg st.data .rsp = X.F ∧
    st.data.df = false ∧
    ((st.pc = Host.addrOf (k + 47) ∧ 0 < chunksOf X.E ∧ reg st.data .rbp = hc.ptr ∧
        reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E)) ∨
      (st.pc = Host.addrOf (k + 195) ∧ chunksOf X.E = 0 ∧ reg st.data .rax = BitVec.ofNat 64 8 ∧
        reg st.data .r13 = BitVec.ofNat 64 0))

end

end

public section

section
variable [Host]

/-! ## The old buffer is not read after the reserve -/

omit [Host] in
/-- **The regions of the walks after the reserve.** A walk has a load only at an address in a region of its start state
(`SState.loadAt`), so these are all that the resize's own code reads once `do_reserve_and_handle` has returned:
- `rsvPostS` (its return): the frame and the table's header;
- `rsz72S` (the setup): these and `malloc`'s GOT slot;
- `malS`, `frS` (the call of `malloc`, `.LBB507_16`, the failed allocation): the frame;
- `malPostS` (after `malloc`): the frame, the new chunk's `Vec` in the NEW buffer (24 bytes) and the header's length. -/
theorem xrsz_regions (H : Nat) : (rsvPostS H).regions = [176, 24] ∧ (rsz72S H).regions = [176, 24, 8] ∧
    malS.regions = [176] ∧ frS.regions = [176] ∧ (malPostS H).regions = [176, 24, 8] := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Host] in
/-- **No region outside the new buffer has a byte of the old buffer**: not the frame, the table's header or `malloc`'s GOT slot.
With `xrsz_regions`, the resize's code reads no byte of the old buffer after the reserve, but where the new buffer is made of
the same bytes. (The runtime's own code may: the old buffer is then its memory.) -/
theorem RInit.old_unread [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hi : RInit rt S m0 K X X.d0) (hF : FrameFit S X.F) {q : BitVec 64}
    (hq : InRange (X.F - 8#64) 176 q ∨ hdr X.hb q ∨ InRange (gotAddr "malloc") 8 q) : ¬ InRegions (X.hc0.block 24) q :=
  fun hb ↦ by
    have hl := inLive_of_block hi.live hb
    rcases hq with hq | hq | hq
    · exact (hi.rs.lowOk q (low_of_frame hF hq)).2.2 hl
    · exact (hi.rs.hdrOk q hq).2.2 hl
    · obtain ⟨b, hb', hin⟩ := hl
      rw [addr_of_sub (gotAddr "malloc") q] at hin
      exact hi.rs.rt.2.2.2.1 b hb' "malloc" (by simp [runtimeSyms]) _ hq hin

/-! ## The allocation loop -/

omit [Host] in
/-- The `XOR` table's leaves after `malloc`: the failure, the next chunk, the last. -/
theorem xmal_post {Ls : List Leaf} (h : run xorTab.seg (jumpTable xorTab.seg) cutsX 27 (malPostS xorTab.H) = some Ls) :
    ∀ lf ∈ Ls, PostLeafOk xorTab 24 44 lf := by
  rw [wXMalPost] at h
  cases h
  intro lf hlf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · post_fail
  · post_next
  · post_last

/-- **A step of the allocation loop**: `malloc(cb)`, chunk `j`'s `Vec` written, to the next chunk
or, after the last, the length stored and on to `.LBB507_16`; or, the allocation failing, a stop. -/
theorem xmal_step {Stp : MachineState → Prop} [AllocEnds Stp] {k k1 : Nat} (hp : Placed xorTab.seg k) (hp1 : Placed xorTab.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) {j : Nat} {st : MachineState}
    (h : XMLoop k rt S m0 K X j st) :
    Eventually (step1 Host.exe) (fun st' ↦ (if j + 1 = chunksOf X.E then XTest k rt S m0 K X st'
      else XMLoop k rt S m0 K X (j + 1) st') ∨ Stp st') st :=
  (mal_step_gen (Stp := Stp) (i0 := 24) (i1 := 27) (iL := 44) hp hp1 wXMal (by decide +kernel) wXMalPost (xmal_post wXMalPost) wXFail rfl
    (by decide) (by decide) hmal hy hx h rfl).mono fun _ h' ↦ h'.imp_left And.left

/-- **The allocation loop**, from chunk `j`: the chunks allocated, at `.LBB507_16`, or a stop. -/
theorem xmal_loop {Stp : MachineState → Prop} [AllocEnds Stp] {k k1 : Nat} (hp : Placed xorTab.seg k) (hp1 : Placed xorTab.fail k1) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) :
    ∀ n j, chunksOf X.E - j = n → ∀ st, XMLoop k rt S m0 K X j st →
      Eventually (step1 Host.exe) (fun st' ↦ XTest k rt S m0 K X st' ∨ Stp st') st :=
  fun n j hn st h ↦ (mal_loop_gen (Stp := Stp) (i0 := 24) (i1 := 27) (iL := 44) hp hp1 wXMal (by decide +kernel) wXMalPost (xmal_post wXMalPost)
    wXFail rfl (by decide) (by decide) hmal hy hx n j hn st h rfl).mono fun _ h' ↦ h'.imp_left And.left

/-- **To the allocation loop** (`.LBB507_11`): the buffer, past the table's chunks, `malloc` from
its GOT slot. -/
theorem xr72_spec {k : Nat} (hp : Placed xorTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) {st : MachineState}
    (h : XR72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (XMLoop k rt S m0 K X X.c0) st := by
  obtain ⟨hpc, hlt, σ, hc, hs, hrsp, hdf, hrbx, hr12, hr15⟩ := h
  have hF := hy.frame
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.hb, 24), (gotAddr "malloc", 8)]
    with roRegions := [2] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi ↦ inRange_off0 hi (by decide)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨fun i hi ↦ (hs.rs.hdrOk _ (hHd i hi)).1, hy.hdrNw⟩,
      ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hgl : ∀ i < 8, ¬ low X.F S (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.got _ (by simp [runtimeSyms]) i hi
    have hgh : ∀ i < 8, ¬ hdr X.hb (gotAddr "malloc" + BitVec.ofNat 64 i) := fun i hi ↦
      hy.gotHdr _ (by simp [runtimeSyms]) i hi
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl
      · exact frame_apart hF (by decide) hgl
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) fun i hi hl ↦ hy.hdrLow _ (hHd i hi) hl)
      · exact apart_of_not_inRange (by decide) (by decide) hgh
  have hm0 : Match env (rsz72S xorTab.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = X.hb + BitVec.ofInt 64 (-(xorTab.H : Int))
      rw [hrbx]
      exact (sf_of_hb0 hx.hbT).symm
  have hptr : env.load 1 8 8 = hc.ptr := by
    rw [eval_load (by rw [show env.base 1 = X.hb from rfl]; exact hs.vec.2), ofNat_toNat']
  refine walk_then hp wXR72 hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
  refine .done _ ⟨rfl, Nat.le_refl _, hlt, σ, hc, X.cp0, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
    hm'.df.trans hdf, ?_, ?_, hr15 ▸ hm'.regs .r15 _ rfl, ?_, ?_⟩
  · refine (hm'.regs .rbx _ rfl).trans ?_
    show BinOp.apply .add .W64 (env.load 1 8 8) _ = _
    rw [hptr, add_apply]
    show hc.ptr + BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .r12)
      (BinOp.apply .mul .W64 (reg st.data .r12) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 16) = _
    rw [hr12, centry_eval]
  · refine (hm'.regs .r13 _ rfl).trans hr12
  · refine (hm'.regs .r14 _ rfl).trans ?_
    show env.load 2 0 8 = _
    rw [eval_load (by rw [show env.base 2 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']
  · exact (hm'.regs .rbp _ rfl).trans hptr

/-- **The resize's entry**: `end`'s chunk count against the table's; more and room, to the
allocation loop's setup; more and no room, to the reserve; as many, the length stored again, to
`.LBB507_16`. Fewer is ruled out (`RFacts.c0le`). -/
theorem xrsz_head {k : Nat} (hp : Placed xorTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X)
    (hi : RInit rt S m0 K X X.d0) {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ XR72 k rt S m0 K X st' ∨ XRsv X st' ∨
      XTest k rt S m0 K X st') st := by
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
  have hm0 : Match env (rszS xorTab.H) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show env.load 0 88 8 = X.hb + BitVec.ofInt 64 (-(xorTab.H : Int))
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
  refine walk_then hp wXRsz hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- Fewer chunks: ruled out.
    rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    omega
  · -- As many chunks: to `.LBB507_16`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [show (SBool.not _).eval env = !(SBool.eval env _) from rfl, c_eq] at hc1
    rw [c_or] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1 hc2
    have hs := post hm' (by decide) (by decide) (by decide) (by omega)
    rw [hc1] at hs
    exact .done _ (.inr (.inr ⟨rfl, X.σ0, X.hc0, X.cp0, hs,
      (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf, (hm'.regs .rbp _ rfl).trans hptrv,
      (hm'.regs .r13 _ rfl).trans hCs⟩))
  · -- More chunks, no room: the reserve.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_ja] at hc1
    rw [c_or] at hc2
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    exact .done _ (.inr (.inl ⟨hpc', by omega, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm'.df.trans hdf, hdm.trans hd0, (hm'.regs .rbx _ rfl).trans hsfv, (hm'.regs .r12 _ rfl).trans hc0v,
      (hm'.regs .r15 _ rfl).trans hR15⟩))
  · -- More chunks, room.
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

/-- **The reserve** (`.LBB507_83`): `do_reserve_and_handle` on the chunks' `Vec` for `end`'s chunks,
then back to `.LBB507_11` with room, or a stop. -/
theorem xrsv_spec {Stp : MachineState → Prop} [AllocEnds Stp] {k k2 : Nat} (hp : Placed xorTab.seg k) (hp2 : Placed xorTab.rsv k2) {rt : Runtime} {S : Nat}
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : XRsv X st) :
    Eventually (step1 Host.exe) (fun st' ↦ XR72 k rt S m0 K X st' ∨ Stp st') st := by
  obtain ⟨hpc, hlt, hrsp, hdf, hd0, hrbx, hr12, hr15⟩ := h
  have hroom := hlt
  replace hlt : X.c0 < chunksOf X.E := Nat.lt_of_le_of_lt hi.c0cap hlt
  have hF := hy.frame
  set C := chunksOf X.E with hC
  have hE64 : X.E < 2 ^ 64 := lt_of_wordAt hx.wend
  have hC64 : C < 2 ^ 64 := chunksOf_lt hE64
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k2 + 7)).toBitVec
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi' ↦ by
    rw [hd0]; exact (hi.rs.lowOk _ (frame_low hF hi')).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k2 + 0) := hpc.trans (hp2.label rfl)
  refine walk_then hp2 wXRsv hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! coreReserveSym := hpc1
  subst hpc1'
  have hrsp1 : rspOf d1 = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hfr1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → d1.dmem.get? q = X.d0.get? q := fun q hq ↦
    (push_only hF hm1 hwf rfl rfl (by decide) q hq).trans (congrArg (fun d ↦ Std.ExtHashMap.get? d q) hd0)
  have hi1 : RInit rt S m0 K X d1.dmem :=
    hi.of_low hy (hd0 ▸ hm1.kept hwf) fun q hq ↦ hfr1 q (.inl hq)
  -- The header is the `RowSet`'s start, which RBX holds.
  have hrdi1 : reg d1 .rdi = X.hb := by
    rw [show reg d1 .rdi = reg st.data .rbx from hm1.regs .rdi _ rfl, hrbx, hx.hbT]
    exact (BitVec.add_zero X.sf).symm
  have hrsi1 : (reg d1 .rsi).toNat = X.c0 := by
    rw [show reg d1 .rsi = reg st.data .r12 from hm1.regs .rsi _ rfl, hr12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_wordAt hi.len)]
  have hrdx1 : (reg d1 .rdx).toNat = C - X.c0 := by
    rw [show reg d1 .rdx = reg st.data .r15 from hm1.regs .rdx _ rfl, hr15, BitVec.toNat_ofNat,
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
        have e : reg d1 .rcx = BitVec.ofNat 64 8 := hm1.regs .rcx (.lit 8) rfl
        rw [e]; rfl, by
        have e : reg d1 .r8 = BitVec.ofNat 64 24 := hm1.regs .r8 (.lit 24) rfl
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
    have hrsp2' : reg st2.data .rsp = X.F := by
      show rspOf st2.data = X.F
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    have hk : ∀ r ∈ [Reg64.rbx, .r15], reg st2.data r = reg st.data r := fun r hr ↦
      (hsv r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl)).trans (hm1.regs r (.reg r) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl))
    have hHd : ∀ i < 24, hdr X.hb (X.hb + BitVec.ofNat 64 i) := fun i hi' ↦
      inRange_off0 hi' (by decide)
    let env2 : Env := Env.ofMachine st2.data [(X.F - 8#64, 176), (X.hb, 24)]
    have hwf2 : env2.WF := by
      refine Env.wf_of ⟨⟨fun i hi' ↦ (hs2.rs.lowOk _ (frame_low hF hi')).1, hF.noWrap⟩,
        ⟨fun i hi' ↦ (hs2.rs.hdrOk _ (hHd i hi')).1, hy.hdrNw⟩, trivial⟩ ?_
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact frame_apart hF (by simp) fun i hi' hl ↦ hy.hdrLow _ (hHd i hi') hl
    have hm2 : Match env2 (rsvPostS xorTab.H) st2.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      · show reg st2.data .rbx = X.hb + BitVec.ofInt 64 (-(xorTab.H : Int))
        rw [hk .rbx (by simp), hrbx]
        exact (sf_of_hb0 hx.hbT).symm
    have e80 : X.hb + BitVec.ofNat 64 16 = X.hb + 16#64 := rfl
    refine walk_then hp2 wXRsvPost hwf2.toWFRo ⟨trivial, trivial⟩ (hpc2.trans hret1) hm2 ⟨?_, trivial⟩
    rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
    have hpc3' : pc3 = Host.addrOf (k + 16) := hpc3.trans (hp.label rfl)
    subst hpc3'
    have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
    refine .done _ (.inl ⟨rfl, hlt, σ', hc', hdm ▸ hs2, (hm3.regs .rsp _ rfl).trans (fb_add8 X.F),
      hm3.df.trans hdf2, (hm3.regs .rbx _ rfl).trans ((hk .rbx (by simp)).trans hrbx), ?_,
      (hm3.regs .r15 _ rfl).trans ((hk .r15 (by simp)).trans hr15)⟩)
    refine (hm3.regs .r12 _ rfl).trans ?_
    exact eval_load (by rw [show env2.base 1 = X.hb from rfl, e80]; exact hs2.len)
  · exact .done _ (.inr hstop)

/-- **`.LBB507_16`**: no chunk, to the job; else to the copy. -/
theorem xtest_spec {k : Nat} (hp : Placed xorTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {st : MachineState}
    (h : XTest k rt S m0 K X st) :
    Eventually (step1 Host.exe) (XRszEnd k rt S m0 K X) st := by
  obtain ⟨hpc, σ, hc, cp, hs, hrsp, hdf, hrbp, hr13⟩ := h
  have hF := hy.frame
  have hC64 : chunksOf X.E < 2 ^ 64 := by have := hs.capC; have := hc.cap.isLt; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)).eval env =
      decide (chunksOf X.E = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r13) (reg st.data .r13))
      (BitVec.ofNat 64 0) = _
    rw [hr13, and_self_apply, eq_apply hC64 (by decide)]
  refine walk_then hp wXTest hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- No chunk: the job.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hz] at hc1
    have hC0 : chunksOf X.E = 0 := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
    exact .done _ ⟨σ, hc, cp, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf,
      .inr ⟨rfl, hC0, hm'.regs .rax _ rfl, (hm'.regs .r13 _ rfl).trans (by rw [← hC0]; exact hr13)⟩⟩
  · -- To the copy.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hz] at hc1
    have hC0 : chunksOf X.E ≠ 0 := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
    exact .done _ ⟨σ, hc, cp, hdm ▸ hs, (hm'.regs .rsp _ rfl).trans (fb_add8 X.F), hm'.df.trans hdf,
      .inl ⟨rfl, Nat.pos_of_ne_zero hC0, (hm'.regs .rbp _ rfl).trans hrbp, (hm'.regs .r13 _ rfl).trans hr13⟩⟩

/-- From `.LBB507_11`: the allocation loop to `.LBB507_16`, or a stop. -/
theorem xr72_done {Stp : MachineState → Prop} [AllocEnds Stp] {k k1 : Nat} (hp : Placed xorTab.seg k) (hp1 : Placed xorTab.fail k1) {rt : Runtime}
    {S : Nat} (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) {st : MachineState} (h : XR72 k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ XTest k rt S m0 K X st' ∨ Stp st') st :=
  Eventually.bind (xr72_spec hp hy hx h) fun st1 h1 ↦ xmal_loop (Stp := Stp) hp hp1 hmal hy hx _ X.c0 rfl st1 h1

/-- **The `XOR` table's chunks resized**, from the tasks' end (`.LBB507_9`, `RStart`): to `XRszEnd`, or to a stop entry (an
allocation fails). -/
theorem xresize_spec {Stp : MachineState → Prop} [AllocEnds Stp] {k k1 k2 : Nat} (hp : Placed xorTab.seg k) (hp1 : Placed xorTab.fail k1)
    (hp2 : Placed xorTab.rsv k2) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts xorTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ XRszEnd k rt S m0 K X st' ∨ Stp st') st := by
  have test : ∀ st', (XTest k rt S m0 K X st' ∨ Stp st') →
      Eventually (step1 Host.exe) (fun st' ↦ XRszEnd k rt S m0 K X st' ∨ Stp st') st' := fun st' h' ↦
    h'.elim (fun h ↦ Eventually.mono (xtest_spec hp hy h) fun _ ↦ .inl) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (xrsz_head hp hy hx hi h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact Eventually.bind (xr72_done (Stp := Stp) hp hp1 hmal hy hx h1) test
  · refine Eventually.bind (xrsv_spec (Stp := Stp) hp hp2 hres hy hx hi h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact Eventually.bind (xr72_done (Stp := Stp) hp hp1 hmal hy hx h2) test
    · exact .done _ (.inr h2)
  · exact test _ (.inl h1)

end

end

#guard_axioms xresize_spec

end ProverX64V3Clmul.Trace.Append.Body
