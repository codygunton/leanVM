module

public import ProverX64V3Clmul.Execute.ErrNew.Kit
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.ErrNew.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `ExecError::new`'s calls and its end (x86-64)

From the site's name to the error: `format_inner` of the name and the line (`fmt_step`, its
`String` in the frame at `24`, `fmtRet_step`); else `malloc` of the name's length (`mal_step`),
`handle_error` on its failure (a stop entry) and `memcpy` of the name into the block
(`malRet_step`, `mcp_step`), or the empty name's `String` (`str_step`); then the error's 104
bytes at `out` and `ret` (`tail_step`).

`format_inner` writes its result into the frame, which is not the function's outer memory: its
`CallEff` takes the result's 24 bytes as the callee's range `clim` (`callEff_rt`).
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute (unknownFnLabel lineTemplateLabel errConsts errConstRegions fmtDigits_mem
  strWriteVt_mem)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off cZero cZero_spec
  add_ofNat_sub)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverX64V3Clmul.Execute.ExecErrorNew (code)

set_option Elab.async false

public section

/-! ## The walks -/

@[expose] public section

sym_walk wFmt := run code (jumpTable code) [] fmt.i fmt.S
sym_walk wFmtRet := run code (jumpTable code) [100] fmtRet.i fmtRet.S
sym_walk wMal := run code (jumpTable code) [] mal.i mal.S
sym_walk wMalRet := run code (jumpTable code) [91] malRet.i malRet.S
sym_walk wMcp := run code (jumpTable code) [] mcp.i mcp.S
sym_walk wStr := run code (jumpTable code) [100] str.i str.S
sym_walk wTail := run code (jumpTable code) [] tail.i tail.S

end

/-! ## Addresses -/

theorem addr_add2 (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem scratch_ret {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

section
variable [Host] {E : RunCfg} {Stp : MachineState → Prop} {rt : Runtime} {S S' : Nat} {σ0 : RtState} {m0 : MachineData} {k : Nat}

/-- A write limit on the frame below the return address: the function's stack. -/
theorem inLim_scr {env : Env} (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 144) {a : BitVec 64}
    (ha : InLim env lim a) : scratch m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hst := hpre.pre.1.1
  have hb0 := frameBase_toNat hst hS
  have := hst.1
  have := hst.2.1
  unfold scratch
  rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub hst.1]; omega), rsp_sub hst.1]
  omega

/-- A cut inside the function without regions of its own: its regions are `frameRs`. -/
theorem mk_frameRs {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H (mk i [] regs words al ret ro r14) P g st rel) :
    (mk i [] regs words al ret ro r14).regions g = frameRs m0 := by
  rw [mk_regions hA]
  exact List.append_nil _

/-- **A call into the runtime from a cut without regions of its own** is a `CallEff`: its
footprint the runtime's memory, its scratch stack and what was not data memory; its gift `G` in
the callee's ranges `clim`. -/
theorem callEff_rt (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : S' + 144 ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} {st : MachineState} (hreg : A.regions g = frameRs m0) {d1 d2 : MachineData}
    (hk1 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 144) {σ' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPost rt S' σ0 σ' G d1 d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0) m0 B g' p clim
      (fun a ↦ σ0.own a ∨ scratch d1 S' a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ0.own) where
  frame := hpost.2.2.2.1.mono fun a h ↦ by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG a h)
    · exact .inr (.inl (.inr (.inr h)))
  rc a h := by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (scratch_out hpre hS hd h)
    · exact (hk1.isNoneRt h).imp_left .inl
  apart r b n hr i hi h := by
    obtain ⟨hm, hno⟩ := frameRs_bytes hE hpre (by omega) hreg hr hi
    rcases h with h | h | h
    · exact hno (.inl h)
    · exact hno (scratch_out hpre hS hd h)
    · have := hk1.getRt (fun h ↦ hno (.inl h)) hm
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt fun a h ↦ ⟨.inl h, .inl h⟩
  saved := hpost.1.1

/-- A string of `errConsts`: not wrapping, its bytes read only. -/
theorem errConst_facts (hpre : Pre E rt S σ0 m0) {l : Label} {bs : List UInt8}
    (hmem : (l, bs) ∈ errConsts) : NoWrap (addrOf l) bs.length ∧
      ∀ i < bs.length, RoByte E σ0 S m0 (addrOf l + BitVec.ofNat 64 i) := by
  obtain ⟨heb, hca⟩ := hpre.pre.2.2.2.2.2.2.2.2.2
  have hc := hca _ (List.mem_map_of_mem (f := fun p ↦ (addrOf p.1, p.2.length)) hmem)
  have hmap : Mapped m0.dmem (addrOf l) bs.length := fun j hj ↦ by
    rw [heb _ hmem j hj]; rfl
  have hr : Reads E (InRange (addrOf l) bs.length) := errConst_reads (p := (l, bs)) hpre hmem
  exact ⟨hc.1, fun i hi ↦ ConstArea.roByte hmap hc hpre.pre.1.1 hr hi⟩

/-- `format_inner`'s template: not wrapping, its bytes read only. -/
theorem tmpl_facts (hpre : Pre E rt S σ0 m0) :
    NoWrap (addrOf lineTemplateLabel) 13 ∧
      ∀ i < 13, RoByte E σ0 S m0 (addrOf lineTemplateLabel + BitVec.ofNat 64 i) :=
  errConst_facts hpre (bs := [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0])
    (by simp [errConsts])

/-! ## `format_inner` -/

/-- **`format_inner`** of the name and the line: the `String` at frame offset `24` (`fmtRet`). -/
theorem fmt_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : S' + 144 ≤ S)
    (hfmt : ∀ σ, SiteFormatFn Stp E rt S' σ) (hnext : Reach Stp E rt S σ0 m0 k fmtRet (StrP rt σ0 S m0 27 28)) :
    Reach Stp E rt S σ0 m0 k fmt (NameP rt σ0 m0) := by
  intro g st hA
  have hS0 : 144 ≤ S := by omega
  obtain ⟨hP0, hname⟩ := hA.p
  obtain ⟨hlt63, hnnw, hnro⟩ := NameOk.facts hpre hname
  have h0 := mk_h0 hA
  have hreg := mk_frameRs hA
  have hst := hpre.pre.1.1
  have hbt := frameBase_toNat hst hS0
  refine At2.walkE hE hp hA (cut_in hE hpre hS0 (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := []) (jt := jumpTable code) wFmt ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := call_rsp h0 hm rfl
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hP1 : P0 rt σ0 m0 g st1.data := P0.step (g := g) hpre hS0 hP0 hm hA.wf rfl rfl h0
    (lim := [(0, 0, 96)]) (by decide +kernel) (by decide)
  have hro1 : ∀ {a}, RoByte E σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun ha ↦ mk_ro' hpre hS0 hA hm (lim := [(0, 0, 96)]) (by decide +kernel) (by decide) ha
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24 :=
    (hm.regs .rdi (.ptr 0 24) rfl).trans (eval_ptr h0 24)
  have hrdx : reg st1.data .rdx = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 64 :=
    (hm.regs .rdx (.ptr 0 64) rfl).trans (eval_ptr h0 64)
  have hrsi : reg st1.data .rsi = addrOf lineTemplateLabel := hm.regs .rsi (.label _) rfl
  -- the frame's words
  have w48 := wordAt_wr hm h0 (o := 48) (n := 8) (v := .var 24) (by decide) (by decide +kernel)
    (lt8 _)
  have w56 := wordAt_wr hm h0 (o := 56) (n := 8) (v := .var 25) (by decide) (by decide +kernel)
    (lt8 _)
  have w64 := wordAt_wr hm h0 (o := 64) (n := 8) (v := .ptr 0 48) (by decide) (by decide +kernel)
    (lt8 _)
  have w72 := wordAt_wr hm h0 (o := 72) (n := 8)
    (v := .label "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier")
    (by decide) (by decide +kernel) (lt8 _)
  have w80 := wordAt_wr hm h0 (o := 80) (n := 8) (v := .ptr 0 20) (by decide) (by decide +kernel)
    (lt8 _)
  have w88 := wordAt_wr hm h0 (o := 88) (n := 8)
    (v := .label "_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt")
    (by decide) (by decide +kernel) (lt8 _)
  have e48 : (Sym.ptr 0 48).eval (fmt.envAt k g st.data) =
      rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 48 := eval_ptr h0 48
  have e20 : (Sym.ptr 0 20).eval (fmt.envAt k g st.data) =
      rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 20 := eval_ptr h0 20
  have hpre1 : SiteFormatPre rt S' σ0 st1.data := by
    unfold SiteFormatPre
    dsimp only
    rw [hrdx, hrdi, hrsi]
    refine ⟨(rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 48).toNat,
      (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 20).toNat, (g 24).toNat, (g 25).toNat,
      callee_rtpre hpre hS hrsp hk1 hP1.2.1 hP1.2.2.1, hP1.1, ?_, ?_, rfl,
      errBytes_at hpre hro1,
      by rw [← e48]; exact w64, by rw [addr_add2]; exact w72, by rw [addr_add2, ← e20]; exact w80,
      by rw [addr_add2]; exact w88, ?_, ?_, hlt63, frame_outOk hpre hS hrsp hk1, ?_⟩
    · rw [hrsp, hbt]
      have := hpre.pre.2.2.1
      have := hst.1
      omega
    · have h8 := hpre.pre.2.2.1
      have h1 := hst.1
      have h2 := hst.2.1
      rw [toNat_add_ofNat _ 64 (by rw [hbt]; omega), hbt]
      omega
    · rw [ofNat_toNat']; exact w48
    · rw [ofNat_toNat', addr_add2]; exact w56
    · simp only [fmtConstRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨hnw, hro⟩ := tmpl_facts hpre
        exact ro_readOk hpre hS hrsp (fun i hi ↦ RoByte.mapped hA hm (hro i hi)) hnw hro
      · exact frame_readOk hpre hS hrsp hk1 (by decide) (by decide) (by decide) (.inr (by decide))
      · rw [ofNat_toNat']
        exact frame_readOk hpre hS hrsp hk1 (by decide) (by decide) (by decide) (.inr (by decide))
      · rw [ofNat_toNat']
        exact ro_readOk hpre hS hrsp (fun i hi ↦ RoByte.mapped hA hm (hnro i hi)) hnnw hnro
      · rw [ofNat_toNat']
        exact frame_readOk hpre hS hrsp hk1 (by decide) (by decide) (by decide) (.inl (by decide))
      · obtain ⟨hnw, hro⟩ := errConst_facts hpre fmtDigits_mem
        rw [fmtDigits_length] at hnw hro
        exact ro_readOk hpre hS hrsp (fun i hi ↦ RoByte.mapped hA hm (hro i hi)) hnw hro
      · obtain ⟨hnw, hro⟩ := errConst_facts hpre strWriteVt_mem
        rw [strWriteVtBytes_length] at hnw hro
        exact ro_readOk hpre hS hrsp (fun i hi ↦ RoByte.mapped hA hm (hro i hi)) hnw hro
  -- the bytes of the run
  have h1 := hst.1
  have h2 := hst.2.1
  have hfrE : ∀ {o n : Nat}, o + n ≤ 152 → o < 152 → Owns E (InRange (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o) n) :=
    fun hon ho d q hq ↦ hE.stk d q (hpre.acc.stk q (by
      rw [frame_range hpre hS0 hon ho] at hq
      exact (scratchRet_iff hst).mpr (by omega)))
  have hrd : ∀ r, SiteReg st1.data r → Reads E (InRange r.1 r.2) := by
    rintro r ⟨ps, pn, q, sl, r1, r2, r3, r4, hr⟩
    rw [hrdx] at r1 r2 hr
    rw [hrsi] at hr
    have u1 := w64
    have u2 := w80
    rw [e48] at u1
    rw [e20] at u2
    rw [addr_add2] at r2
    obtain rfl := LoopEnv.wordAt_unique r1 u1
    obtain rfl := LoopEnv.wordAt_unique r2 u2
    rw [ofNat_toNat'] at r3 r4
    rw [addr_add2] at r4
    obtain rfl := LoopEnv.wordAt_unique r3 w48
    obtain rfl := LoopEnv.wordAt_unique r4 w56
    intro d p hp
    have hro : ∀ {b : BitVec 64} {n : Nat}, (∀ j < n, RoByte E σ0 S m0 (b + BitVec.ofNat 64 j)) → InRange b n p → E.Rd d p := fun h hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.offset hp
      exact (h i hi).2.2.2 d
    simp only [fmtConstRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, ofNat_toNat'] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hro (tmpl_facts hpre).2 hp
    · exact (hfrE (n := 32) (by decide) (by decide) d p hp).1
    · exact (hfrE (n := 16) (by decide) (by decide) d p hp).1
    · exact hro hnro hp
    · exact (hfrE (n := 4) (by decide) (by decide) d p hp).1
    · have h := (errConst_facts hpre fmtDigits_mem).2
      rw [fmtDigits_length] at h
      exact hro h hp
    · have h := (errConst_facts hpre strWriteVt_mem).2
      rw [strWriteVtBytes_length] at h
      exact hro h hp
  have hsh : AnyStop E ∨ ∀ ps sl : Nat, WordAt st1.data.dmem (reg st1.data .rdx) 8 ps → WordAt st1.data.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl → sl < 2 ^ 59 := by
    refine (NameOk.short hpre hname).imp_right fun h ps sl r1 r4 ↦ ?_
    rw [hrdx] at r1
    have u1 := w64
    rw [e48] at u1
    obtain rfl := LoopEnv.wordAt_unique r1 u1
    rw [ofNat_toNat', addr_add2] at r4
    obtain rfl := LoopEnv.wordAt_unique r4 w56
    exact h
  have hscr : ∀ {q : BitVec 64}, (rspOf m0).toNat - S ≤ q.toNat → q.toNat < (rspOf m0).toNat → scratch m0 S q := fun h h' ↦ by
    unfold scratch
    rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub hst.1]; omega), rsp_sub hst.1]
    omega
  have hT : Thaw E σ0 S' st1.data fun q ↦ InRange (reg st1.data .rdi) 24 q ∨ scratchRet st1.data S' q := by
    refine hpre.acc.thaw.call ((hA.frame.trans (hm.sameOutside_within hA.wf (lim := [(0, 0, 96)]) (by decide +kernel))).mono
      fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with (hq | hq | (hq | hq) | hq) | hq
      · exact .inr (.inl (inLim_scr hpre hS0 h0 (by decide) hq))
      · exact hq.elim
      · exact .inl hq
      · refine .inr (.inl ?_)
        rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub hst.1]; omega), rsp_sub hst.1] at hq
        exact hscr hq.1 (by omega)
      · exact .inr (.inr (.inr hq))
      · exact .inr (.inl (inLim_scr hpre hS0 h0 (by decide) hq))
    · have hcal : ∀ {q : BitVec 64}, scratchRet st1.data S' q → scratch m0 S q := fun h ↦ by
        rw [scr_callee_iff hpre hS hrsp] at h
        exact hscr (by omega) (by omega)
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl (hcal (scratch_ret hq)))
      · rw [hrdi, frame_range hpre hS0 (o := 24) (n := 24) (by decide) (by decide)] at hq
        exact .inr (.inl (hscr (by omega) (by omega)))
      · exact .inr (.inl (hcal hq))
      · exact (hk1.isNoneRt hq).elim .inl fun h ↦ .inr (.inr (.inr h))
  refine Eventually.bindR (At2.callSR (Stp := Stp) hA hm hpc (hfmt σ0)
    ⟨⟨hpre1, ⟨by rw [hrdi]; exact hfrE (by decide) (by decide), hrd, hT, hsh⟩⟩, fun q hq ↦ hpre.acc.stk _ (scr_callee hpre hS hrsp hq)⟩ rfl (σ := [])
    (res := []) (resM := [(0, 24, 27), (0, 32, 28), (0, 40, 29)]) (p := 4) (lim := [(0, 0, 96)])
    (clim := [(0, 24, 48)]) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data S' a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h ↦ h.elim (hnext _ _) fun h ↦ .done _ (.inr h)
  rintro st2 ⟨hdf2, σ', eb, hpost, hno, ⟨cap, pt, hcap, hcap63, hptr, heb⟩, hls, hha, hhk⟩
  have hG : ∀ a, InRange (reg st1.data .rdi) 24 a → InLim (fmt.envAt k g st.data) [(0, 24, 48)] a :=
    fun a h ↦ by
      rw [hrdi, frame_range hpre hS0 (o := 24) (n := 24) (by decide) (by decide)] at h
      exact ⟨_, List.mem_singleton_self _, _, _, h0, by dsimp only; rw [hbt]; omega,
        by dsimp only; rw [hbt]; omega⟩
  have hw27 : word st2.data.dmem (reg st1.data .rdi) = BitVec.ofNat 64 cap := word_of_wordAt hcap
  have hw28 : word st2.data.dmem (reg st1.data .rdi + 8#64) = BitVec.ofNat 64 pt :=
    word_of_wordAt hptr
  have hb0 : (fmt.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 144 := Env.base_eq h0
  have g27 : gC [] [] [(0, 24, 27), (0, 32, 28), (0, 40, 29)] (fmt.envAt k g st.data) st2.data 27 =
      BitVec.ofNat 64 cap := by
    show word st2.data.dmem ((fmt.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
    rw [hb0, ← hrdi, hw27]
  have g28 : gC [] [] [(0, 24, 27), (0, 32, 28), (0, 40, 29)] (fmt.envAt k g st.data) st2.data 28 =
      BitVec.ofNat 64 pt := by
    show word st2.data.dmem ((fmt.envAt k g st.data).base 0 + BitVec.ofNat 64 32) = _
    rw [hb0, ← hw28, hrdi, addr_add2]
  have hcap64 : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨callEff_rt hE hpre hS hreg hk1 hrsp hpost hG, (fun c hc ↦ by cases hc),
    fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 24, 27), (0, 32, 28), (0, 40, 29)])
      (l := fmt.dirty ++ [(0, 0, 96)] ++ [(0, 24, 48)]) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), hdf2, σ', eb, ⟨hpost.2.1, hpost.2.2.1, hpost.tail,
      fun a ha ↦ ?_, hP1.2.2.2.trans hhk⟩, ?_, hls, fun b hb ↦ handed_up hpre hk1 (hha b hb)⟩
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact .inl h
    · exact hk1.isNoneRt h
    · exact absurd ha (hno a ⟨_, List.mem_singleton_self _, h⟩)
  · rw [g27, g28]
    refine ⟨by rw [hcap64]; exact hcap63, ?_⟩
    rcases heb with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨fun h ↦ hne ?_, by rw [hcap64]⟩
      rw [← hcap64, h]
      rfl

/-! ## The `String` at frame offset `24` -/

/-- **After `format_inner`**: to the error's fields (`tail`), `out` its new region. -/
theorem fmtRet_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hnext : Reach Stp E rt S σ0 m0 k tail (StrP rt σ0 S m0 27 28)) :
    Reach Stp E rt S σ0 m0 k fmtRet (StrP rt σ0 S m0 27 28) := by
  intro g st hA
  obtain ⟨h18, h19⟩ := mk_slots hA
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := [100]) (jt := jumpTable code) wFmtRet ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hreg : tail.regions (gOf [] (fmtRet.envAt k g st.data)) =
      frameRs m0 ++ [(reg m0 .rdi, errBytes)] := by
    refine (edge_regions (c := fmtRet) hA.fixed h18 h19 (σ := []) (by decide) rfl rfl).trans ?_
    show frameRs m0 ++ [(g 5, 104)] = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    rfl
  exact hnext _ _ (step_to (B := tail) hA hm hpc (σ := []) (p := 4) (lim := [])
    (by decide +kernel) (fresh_out hpre hS hreg rfl (hA.kept.trans (hm.kept_ro hA.wf)))
    (fun q hq ↦ by cases hq) rfl (by decide +kernel)
    (StrP.step hpre hA.p (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel))
      (hm.kept_ro hA.wf) (fun a ⟨q, hq, _⟩ ↦ by cases hq) hm.df rfl rfl))

/-- **The empty name's `String`, or the copied name's**, to the frame at `24`: to the error's
fields (`tail`). -/
theorem str_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hnext : Reach Stp E rt S σ0 m0 k tail (StrP rt σ0 S m0 27 28)) :
    Reach Stp E rt S σ0 m0 k str (StrP rt σ0 S m0 25 26) := by
  intro g st hA
  obtain ⟨h18, h19⟩ := mk_slots hA
  have h0 := mk_h0 hA
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := [100]) (jt := jumpTable code) wStr ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hreg : tail.regions (gOf [(27, .var 25), (28, .var 26), (29, .var 25)]
      (str.envAt k g st.data)) = frameRs m0 ++ [(reg m0 .rdi, errBytes)] := by
    refine (edge_regions (c := str) hA.fixed h18 h19
      (σ := [(27, .var 25), (28, .var 26), (29, .var 25)]) (by decide) rfl rfl).trans ?_
    show frameRs m0 ++ [(g 5, 104)] = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    rfl
  exact hnext _ _ (step_to (B := tail) hA hm hpc (σ := [(27, .var 25), (28, .var 26),
    (29, .var 25)]) (p := 4) (lim := [(0, 24, 48)])
    (by decide +kernel) (fresh_out hpre hS hreg rfl (hA.kept.trans (hm.kept_ro hA.wf)))
    (fun q hq ↦ by cases hq) rfl (by decide +kernel)
    (StrP.step hpre hA.p (hm.sameOutside_within hA.wf (lim := [(0, 24, 48)]) (by decide +kernel))
      (hm.kept_ro hA.wf) (fun a h ↦ .inl (inLim_frame hpre hS h0 (by decide) h)) hm.df rfl rfl))

/-! ## `malloc` and `memcpy` -/

/-- **`malloc` of the name's length**: its result (ghost 26), null or the name's block. -/
theorem mal_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : S' + 144 ≤ S)
    (hmal : ∀ σ, MallocFn E rt S' σ) (hnext : Reach Stp E rt S σ0 m0 k malRet (MalRetP rt σ0 S m0)) :
    Reach Stp E rt S σ0 m0 k mal (MalP rt σ0 m0) := by
  intro g st hA
  have hS0 : 144 ≤ S := by omega
  obtain ⟨⟨hP0, hname⟩, hne⟩ := hA.p
  have h0 := mk_h0 hA
  have hreg := mk_frameRs hA
  refine At2.walkE hE hp hA (cut_in hE hpre hS0 (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := []) (jt := jumpTable code) wMal ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := call_rsp h0 hm rfl
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hP1 : P0 rt σ0 m0 g st1.data := P0.step (g := g) hpre hS0 hP0 hm hA.wf rfl rfl h0
    (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hrdi : reg st1.data .rdi = g 25 := hm.regs .rdi (.var 25) rfl
  refine Eventually.bindR (At2.callR hA hm hpc (hmal σ0).spec
    ⟨⟨callee_rtpre hpre hS hrsp hk1 hP1.2.1 hP1.2.2.1,
      by rw [hrdi]; exact Nat.pos_of_ne_zero fun h ↦ hne (BitVec.eq_of_toNat_eq h), (by call_rule hP1.1)⟩,
      fun q hq ↦ hpre.acc.stk _ (scr_callee hpre hS hrsp hq)⟩ rfl (σ := [])
    (res := [(.rax, 26)]) (resM := []) (p := 4) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data S' a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h ↦ hnext _ _ h
  rintro st2 ⟨⟨σ', hpost, hres, hhk⟩, hdf2⟩
  rw [hrdi] at hres
  refine ⟨callEff_rt hE hpre hS hreg hk1 hrsp hpost (fun a h ↦ h.elim), (fun c hc ↦ by cases hc),
    fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 26)] []) (l := mal.dirty ++ [(0, 0, 8)] ++ [])
      (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)), hdf2, hname, hne, ?_⟩
  rcases hres with ⟨h0', -, hr⟩ | ⟨hne', hH, -, hl⟩
  · exact .inl ⟨h0', hr⟩
  · refine .inr ⟨σ', ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha ↦ ?_, hP1.2.2.2.trans hhk⟩, hne',
      handed_up hpre hk1 hH, fun b ↦ ?_⟩
    · rcases hpost.2.2.2.2.1 a ha with h | h | h
      · exact .inl h
      · exact hk1.isNoneRt h
      · exact h.elim
    · rw [hl, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h ↦ .inr (h ▸ List.mem_singleton_self _))
          (fun h ↦ .inl ⟨h, by simp⟩),
        fun h ↦ h.elim (fun h ↦ .inr h.1) (fun h ↦ .inl (List.mem_singleton.mp h))⟩

/-- **After `malloc`**: `handle_error` on a null result, a stop entry; else `memcpy` (`mcp`). -/
theorem malRet_step (hstp : ∀ st, ProverAsm.Statement.AtAllocFailure st → ProverAsm.Runtime.AbortStop st ∧ Host.refuses → Stp st) (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    (hnext : Reach Stp E rt S σ0 m0 k mcp (McpP rt σ0 S m0)) :
    Reach Stp E rt S σ0 m0 k malRet (MalRetP rt σ0 S m0) := by
  intro g st hA
  obtain ⟨hdf, hname, hne, hres⟩ := hA.p
  have h0 := mk_h0 hA
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := [91]) (jt := jumpTable code) wMalRet ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (hstp _ ⟨_, by decide, hpc.1⟩
        ⟨.inr ⟨hpc.1, by rw [show reg st'.data .rdi = 1#64 from hm.regs .rdi (.lit 1) rfl]; decide⟩,
          hres.elim And.right fun ⟨_, _, h, _⟩ ↦ absurd (of_decide_eq_true (cZero_spec (x := .var 26) hc.1).symm) h⟩)),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h26 : g 26 ≠ 0 := fun h ↦
    absurd ((cZero_spec (x := .var 26) hc.1).trans (decide_eq_true h)) Bool.false_ne_true
  have hb := hres.resolve_left fun h ↦ h26 h.1
  exact hnext _ _ (step_to (B := mcp) hA hm hpc (σ := []) (p := 4) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl (by decide +kernel)
    ⟨hm.df.trans hdf, hname, hne, hb.step hpre (hm.sameOutside_within hA.wf (lim := [])
      (by decide +kernel)) (hm.kept_ro hA.wf) (fun a ⟨q, hq, _⟩ ↦ by cases hq) rfl rfl⟩)

/-- **`memcpy` of the name into its block**: the `String` (`str`). -/
theorem mcp_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : S' + 144 ≤ S)
    (hmcp : MemcpyFn E S') (hrE : E.rt = rt) (hnext : Reach Stp E rt S σ0 m0 k str (StrP rt σ0 S m0 25 26)) :
    Reach Stp E rt S σ0 m0 k mcp (McpP rt σ0 S m0) := by
  intro g st hA
  have hS0 : 144 ≤ S := by omega
  obtain ⟨hdf, hname, hne, σ1, hrt, h26, hH, hls⟩ := hA.p
  obtain ⟨hlt63, hnnw, hnro⟩ := NameOk.facts hpre hname
  have h0 := mk_h0 hA
  have hreg := mk_frameRs hA
  have hst := hpre.pre.1.1
  have hbt := frameBase_toNat hst hS0
  refine At2.walkE hE hp hA (cut_in hE hpre hS0 (mk_regions hA) (by decide) (by decide) (by decide) _ more0) (cuts := []) (jt := jumpTable code) wMcp ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := call_rsp h0 hm rfl
  have hk01 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
  have hrsi : reg st1.data .rsi = g 24 := hm.regs .rsi (.var 24) rfl
  have hrdx : reg st1.data .rdx = g 25 := hm.regs .rdx (.var 25) rfl
  have hn0 : 0 < (g 25).toNat := Nat.pos_of_ne_zero fun h ↦ hne (BitVec.eq_of_toNat_eq h)
  -- a block byte is none of the entry's data the function reads, nor its stack
  have hblk : ∀ j < (g 25).toNat, (σ0.own (g 26 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 26 + BitVec.ofNat 64 j)) ∧ ¬scratchRet m0 S (g 26 + BitVec.ofNat 64 j) :=
    fun j hj ↦ ⟨((hH.2.2 j hj).1.imp_right fun h ↦ h.elim id False.elim), (hH.2.2 j hj).2.2⟩
  have hmro : ∀ {a}, RoByte E σ0 S m0 a → ∀ j < (g 25).toNat, g 26 + BitVec.ofNat 64 j ≠ a :=
    fun ha j hj he ↦ (hblk j hj).1.elim (fun h ↦ ha.2.1 (he ▸ h)) fun h ↦ not_unm ha.1 (he ▸ h)
  have hpre1 : MemcpyPre st1.data := by
    unfold MemcpyPre
    dsimp only
    rw [hrdi, hrsi, hrdx]
    refine ⟨callee_stack hpre (S' := 0) (by omega) hrsp hk1,
      fun i hi ↦ hk01 _ (hH.1 i hi), fun i hi ↦ RoByte.mapped hA hm (hnro i hi), hH.2.1, hnnw,
      LoopEnv.apart_of_forall hH.2.1 hnnw hn0 hn0 fun j hj hr ↦ ?_,
      LoopEnv.apart_of_forall hH.2.1 (by unfold NoWrap; rw [hrsp, hbt]; have := hst.2.1; omega)
        hn0 (by decide) fun j hj hr ↦ ?_⟩
    · have hidx := addr_sub (g 24) (g 26 + BitVec.ofNat 64 j)
      exact hmro (hnro _ hr) j hj hidx
    · refine (hblk j hj).2 ((scratchRet_iff hst).mpr ?_)
      rw [hrsp] at hr
      rw [X64.FinishGrow.inRange_nat (b := rspOf m0 - BitVec.ofNat 64 144) (n := 8)
        (by unfold NoWrap; rw [hbt]; have := hst.2.1; omega), hbt] at hr
      have := hst.1
      omega
  have hso0 := hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hlive : (g 26, (g 25).toNat) ∈ σ1.live := (hls _).mpr (.inr (List.mem_singleton_self _))
  have hrt1 := hrt.step hso0 hk01 (fun a h ↦ mine_rt hpre hrt (.inl (inLim_frame hpre hS0 h0 (by decide) h)))
    fun a h ↦ .inl (mine_ok hpre (.inl (inLim_frame hpre hS0 h0 (by decide) h))).1
  have hout : SameOutside m0.dmem st1.data.dmem (CallW σ0 S m0 fun _ ↦ False) := by
    refine (hA.frame.trans hso0).mono fun a h ↦ ?_
    rcases h with (h | h | (h | h) | h) | h
    · exact .inr (.inl (inLim_scr hpre hS0 h0 (by decide) h))
    · exact h.elim
    · exact .inl h
    · exact .inr (.inl (Nat.lt_of_lt_of_le h (Nat.sub_le _ _)))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl (inLim_scr hpre hS0 h0 (by decide) h))
  have hlv : ∀ q, InRange (g 26) (g 25).toNat q → E.Rd st1.data.dmem q ∧ E.Wr st1.data.dmem q := fun q hq ↦
    (hE.live σ1 _ (hrE ▸ hrt1.1) hrt1.2.1 q ⟨_, hlive, hq⟩).imp_right fun h ↦ h (hpre.acc.thaw _ hout q (by
      rw [addr_sub (g 26) q]
      exact (hblk _ hq).1.elim .inl fun h ↦ .inr (.inr (.inr h))))
  have hrd1 : ∀ q, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat q → E.Rd st1.data.dmem q := fun q hq ↦ by
    rw [hrsi, hrdx] at hq
    rw [addr_sub (g 24) q]
    exact (hnro _ hq).2.2.2 _
  have hwr1 : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → E.Wr st1.data.dmem q := fun q hq ↦ by
    rw [hrdi, hrdx] at hq
    exact (hlv q hq).2
  refine Eventually.bindR (At2.callR hA hm hpc hmcp.spec ⟨⟨⟨hpre1, callee_stack hpre hS hrsp hk1,
    hrE ▸ .of_inv (by call_rule hm.df.trans hdf) hrt1.1 fun q hq ↦ hq.elim (fun hq ↦ by
      rw [hrdi, hrdx] at hq
      obtain ⟨i, hi, rfl⟩ := InRange.offset hq
      exact hrt1.2.1.1 _ hlive i hi) fun hq ho ↦ (hrt1.2.2.2.1 q ho).elim (fun h ↦ hpre.pre.1.2.2.2.1 q (scr_callee hpre hS hrsp hq) h)
        fun h ↦ not_unm (ProverX64V3Clmul.KeccakGkr.stackOk_mapped hpre.pre.1.1 (scr_callee hpre hS hrsp hq)) h⟩, hrd1, hwr1⟩, fun q hq ↦ hpre.acc.stk _ (scr_callee hpre hS hrsp hq)⟩ rfl (σ := []) (res := []) (resM := []) (p := 4) (lim := [(0, 0, 8)])
    (clim := []) (cp := [])
    (Rc := fun a ↦ InRange (g 26) (g 25).toNat a ∨ scratch st1.data S' a)
    (by decide +kernel) ?_) fun st2 h ↦ hnext _ _ h
  rintro st2 ⟨⟨⟨dd, ⟨-, -, hsame, hsaved⟩, hsd⟩, hk12⟩, hdf2⟩
  rw [hrdi, hrdx] at hsame
  have hso12 : SameOutside st1.data.dmem st2.data.dmem
      (fun a ↦ InRange (g 26) (g 25).toNat a ∨ scratch st1.data S' a) := hsame.trans hsd
  have hinb : ∀ {a}, InRange (g 26) (g 25).toNat a → ∃ j < (g 25).toNat, a = g 26 + BitVec.ofNat 64 j :=
    fun {a} h ↦ ⟨_, h, addr_sub (g 26) a⟩
  have hgot : ∀ b ∈ σ1.live, GotApart b.1 b.2 := hrt.2.2.1.1.2.1
  have hk2 : Kept st.data.dmem st2.data.dmem := hk01.trans hk12
  refine ⟨⟨hso12.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, Kept.toRel hk12,
      hsaved.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (l := mcp.dirty ++ [(0, 0, 8)] ++ [])
      (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)),
    hdf2, σ1, [(g 26, (g 25).toNat)], hrt.step (hso0.trans hso12) hk2 (fun a h ↦ ?_) (fun a h ↦ ?_),
    ⟨hlt63, .inr ⟨hne, rfl⟩⟩, hls, fun b hb ↦ ?_⟩
  · rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := hinb h
      exact (hblk j hj).1.imp (fun h ↦ .inl h) id
    · exact .inl (scratch_out hpre hS hrsp h)
  · obtain ⟨hm0, hno⟩ := frameRs_bytes hE hpre hS0 hreg hr hi
    rcases h with h | h
    · obtain ⟨j, hj, he⟩ := hinb h
      rcases (hblk j hj).1 with h' | h'
      · exact hno (.inl (he ▸ h'))
      · exact not_unm hm0 (he ▸ h')
    · exact hno (scratch_out hpre hS hrsp h)
  · rcases h with h | h | h
    · exact mine_rt hpre hrt (.inl (inLim_frame hpre hS0 h0 (by decide) h))
    · obtain ⟨j, hj, rfl⟩ := hinb h
      exact ⟨(hH.2.2 j hj).2.1, fun l hl i hi he ↦ hgot _ hlive l hl i hi (he ▸ h)⟩
    · exact mine_rt hpre hrt (.inl (scr_callee hpre hS hrsp (scratch_ret h)))
  · rcases h with h | h | h
    · exact .inl (mine_ok hpre (.inl (inLim_frame hpre hS0 h0 (by decide) h))).1
    · obtain ⟨j, hj, rfl⟩ := hinb h
      exact .inr (hH.1 j hj)
    · exact .inl (mine_ok hpre (.inl (scr_callee hpre hS hrsp (scratch_ret h)))).1
  · simp only [List.mem_singleton] at hb
    subst hb
    exact handed_kept hk2 hH

/-! ## The error -/

/-- **The fault's bytes**, copied by the tail's leaf from region 1 to `out` at `24`. -/
theorem fault_copy (hpre : Pre E rt S σ0 m0) {env : Env} {S1 : SState}
    {d : MachineData} (hm : Match env S1 d)
    (hb4 : env.regions[4]? = some (reg m0 .rdi, 104))
    (hfw : ∀ i < 72, findWrite 4 (24 + i) S1.mem = some (.load 1 (8 * (i / 8)) 8, i % 8))
    (hb1 : env.base 1 = reg m0 .rcx)
    (hro : ∀ j < 72, env.mem0.get? (reg m0 .rcx + BitVec.ofNat 64 j) =
      m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 j)) :
    ∀ i < faultBytes, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (24 + i)) =
      m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) := by
  intro i hi
  have hi' : i < 72 := hi
  rw [hm.mem 4 _ 104 hb4 (24 + i) (by omega)]
  unfold memByte
  rw [hfw i hi']
  show some (Sym.byteOf (env.load 1 (8 * (i / 8)) 8) (i % 8)) = _
  rw [byteOf_load (by omega) (Nat.le_refl 8), hb1, Nat.div_add_mod, hro i hi']
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hpre.pre.2.2.2.2.1 i hi)
  rw [hy]
  rfl

/-- **The error's fields and `ret`**: `ErrNewPost`. -/
theorem tail_step (hp : Placed code k) (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) :
    Reach Stp E rt S σ0 m0 k tail (StrP rt σ0 S m0 27 28) := by
  intro g st hA
  obtain ⟨hdf, σ1, eb, hrt, ⟨hc63, hceb⟩, hls, hha⟩ := hA.p
  have h0 : (tail.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152) := by
    rw [show (tail.envAt k g st.data).regions = _ from mk_regions hA]
    rfl
  have hb4 : (tail.envAt k g st.data).regions[4]? = some (reg m0 .rdi, 104) := by
    show (tail.regions g)[4]? = _
    rw [show tail.regions g = _ from mk_regions hA]
    show some (g 5, 104) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hb1 : (tail.envAt k g st.data).base 1 = reg m0 .rcx := by
    rw [Env.base_eq (n := 72) (show (tail.envAt k g st.data).regions[1]? = some (g 2, 72) from rfl)]
    exact hA.fixed.regs .rcx
  obtain ⟨hmo, hnwo, hno, -, -⟩ := hpre.pre.2.2.2.1
  refine At2.walkE hE hp hA (cut_in hE hpre hS (mk_regions hA) (by decide) (by decide) (by decide) _ (fun j x hx i hi ↦ by
    match j, hx with
    | 0, hx =>
      cases hx
      have := hpre.acc.out st.data.dmem _ (inRange_at _ hi)
      rw [← show g 5 = reg m0 .rdi from hA.fixed.regs .rdi] at this
      exact ⟨this.1, fun _ ↦ this.2⟩)) (cuts := []) (jt := jumpTable code) wTail ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(4, 0, 104)]) (by decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(4, 0, 104)]) (by decide +kernel)
  have hout : ∀ {a}, InLim (tail.envAt k g st.data) [(4, 0, 104)] a →
      InRange (reg m0 .rdi) errBytes a := fun {a} ⟨q, hq, b, sz, hb, ha1, ha2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hb ha1 ha2
    rw [hb4, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [X64.FinishGrow.inRange_nat hnwo]
    unfold errBytes
    omega
  have hrt' := hrt.step hso (hm.kept_ro hA.wf) (fun a h ↦ mine_rt hpre hrt (.inr (hout h)))
    fun a h ↦ .inl (mine_ok hpre (.inr (hout h))).1
  have hk2 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have w0 := wordAt_wr hm hb4 (o := 0) (n := 8) (v := .var 27) (by decide) (by decide +kernel)
    (lt8 _)
  have w8 := wordAt_wr hm hb4 (o := 8) (n := 8) (v := .var 28) (by decide) (by decide +kernel)
    (lt8 _)
  have hpclt : (pcS.eval (tail.envAt k g st.data)).toNat < 256 ^ 4 := by
    rw [pcS_eval]
    exact Nat.mod_lt _ (by decide)
  have w96 := wordAt_wr hm hb4 (o := 96) (n := 4) (v := pcS) (by decide) (by decide +kernel) hpclt
  rw [pcS_eval] at w96
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  refine .done _ (.inl ⟨h1, h2, hm.df.trans hdf, σ1, eb, ⟨rtPost_saved h3 fun _ h ↦ h, hrt'.1, hrt'.2.1, h4.mono ?_,
    fun a ha ↦ (hrt'.2.2.2.1 a ha).imp_right .inl, hrt'.2.2.1⟩, fun a h ↦ (mine_rt hpre hrt' (by
      obtain ⟨r, hr, hin⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact .inr hin)).1, ⟨(g 27).toNat, (g 28).toNat, w0, hc63, w8, ?_,
      fault_copy hpre hm hb4 (by decide +kernel) hb1 fun j hj ↦
        mk_ro hpre hS hA (fault_ro hpre hj), ?_⟩, hls, fun b hb ↦ handed_kept hk2 (hha b hb),
      hrt'.2.2.2.2⟩)
  · intro a h
    rcases h with h | h | h | h
    · rcases inLim_append.mp h with h | h
      · exact .inr (.inl (inLim_scratch hpre hS h0 mk_dirty h))
      · exact .inr (.inr (.inl (hout h)))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold InRange at h
        unfold scratch InRange
        omega
    · exact .inr (.inr (.inr h))
  · rcases hceb with ⟨h27, rfl⟩ | ⟨h27, rfl⟩
    · exact .inl ⟨by rw [h27]; rfl, rfl⟩
    · refine .inr ⟨fun h ↦ h27 (BitVec.eq_of_toNat_eq (by rw [h]; rfl)), ?_⟩
      rw [ofNat_toNat']
  · show WordAt st'.data.dmem (reg m0 .rdi + 96#64) 4 ((reg m0 .rdx).setWidth 32).toNat
    rw [BitVec.toNat_setWidth, ← show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]
    exact w96

end

end

end ProverX64V3Clmul.Execute.ErrNew
