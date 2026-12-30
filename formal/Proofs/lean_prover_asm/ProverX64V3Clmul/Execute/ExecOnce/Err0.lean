module

public import ProverX64V3Clmul.Execute.ExecOnce.Fmt0

/-!
# `execute_once` (x86-64): `errNew`'s step, the call of `ExecError::new`

At `errNew` (directive 77) the fault is in the frame at `1496` (its tag, ghost 29, `OutOfMemory`
or `Witness` with the message's `String` at `1504`). The walk calls
`ExecError::new(res + 8, program, 0, &fault)` (directive 80). `errNew_step_of`, `errNew_step`: the call's precondition
(`ErrNewPre`), then the cut `errRet` with the error one word into the result (`PR`), or a stop.

The precondition's read-only data are the entry's (`Entry.sites`, `Entry.errBytes`,
`Entry.errAreas`): areas no cut of part P0 writes, so their bytes at the call are the entry's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap NotOwned)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec ErrNewPre ErrNewPost NewErrAt OutOk
  NewStringAt errBytes faultBytes u32Arg SitesAt sitesFoot sitesFoot_of_agree faultTag)
open ProverX64V3Clmul.Hints (HandedAll ConstArea)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
/-- Two offsets from `b`, as one. -/
theorem addr_add2 (b : BitVec 64) (x z : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 z = b + BitVec.ofNat 64 (x + z) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A word read at `a'` in `d'` where `d'` from `a'` reads as `d` from `a`. -/
theorem wordAt_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [he i (List.mem_range.mp hi)]

/-- The callees' stack region of the entry, not wrapping around. -/
theorem stack_noWrap (he : Entry c) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
  obtain ⟨h1, h2, -, -⟩ := stack_facts he
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
      (rspOf c.m0).toNat - (c.S + frameSize) := he.ok.rsp_toNat.2.2.1
  unfold NoWrap
  rw [h3]
  exact stack_noWrap_nat h1 h2

/-- **A byte of a read-only area** is none of the runtime's and off a callee's stack, from the
frame's base. -/
theorem area_off (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} (hd : rspOf d = c.fr.base) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n)
    {i : Nat} (hi : i < n) :
    ¬σ'.own (a + BitVec.ofNat 64 i) ∧ ¬scratchRet d c.S (a + BitVec.ofNat 64 i) :=
  ⟨Fr.not_own_clean hown (he.ok.clean_of_area ha) hi, fun hs =>
    Apart.not_inRange (Apart.symm' ha.2.2.1) ha.2.1 (stack_noWrap he) hi (he.ok.scratch_sub hd hs)⟩

/-- **A read-only area** is a `ConstArea` of a call from the frame's base. -/
theorem constArea_area (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} (hd : rspOf d = c.fr.base) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) :
    ConstArea σ' d c.S a n := by
  obtain ⟨h1, h2, h4, hb⟩ := stack_facts he
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
      (rspOf c.m0).toNat - (c.S + frameSize) := he.ok.rsp_toNat.2.2.1
  have hap : Apart (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) a n :=
    ha.2.2.1
  refine ⟨ha.2.1, ?_, fun i hi => (area_off he hown hd ha hi).1⟩
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [hd, hb, h4]
  omega

/-- **The error's 104 bytes**, one word into the result, are `ExecError::new`'s result from the
frame's base. -/
theorem outOk_res (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} (hd : rspOf d = c.fr.base) (hk : c.fr.Keeps d) :
    OutOk σ' d c.S (c.res + 8#64) errBytes := by
  have hcl : c.fr.Clean c.res 296 := he.ok.clean_of_area he.res
  have hc : c.fr.Clean (c.res + BitVec.ofNat 64 8) 104 := hcl.sub (by decide) (by decide)
  have hnw : NoWrap c.res 296 := he.res.2.1
  have ho : (c.res + 8#64).toNat = c.res.toNat + 8 := by
    unfold NoWrap at hnw
    exact toNat_add_ofNat _ _ (by omega)
  have hin : ∀ x, InRange (c.res + 8#64) 104 x → InRange c.res 296 x := fun x h => by
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [ho]; omega), ho] at h
    rw [inRange_iff hnw]
    omega
  obtain ⟨h1, h2, h4, hb⟩ := stack_facts he
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
      (rspOf c.m0).toNat - (c.S + frameSize) := he.ok.rsp_toNat.2.2.1
  have hap : Apart (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8)
      c.res 296 := he.res.2.2.1
  refine ⟨(hc.mapped hk), hc.1, fun p ⟨r, hr, hp⟩ => ?_,
    fun l hl i hi h => he.resGot l hl i hi (hin _ h), ?_⟩
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
    exact Fr.not_own_clean hown hc hi
  · show Apart (c.res + 8#64) 104 (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8)
    unfold Apart at hap ⊢
    rw [h3] at hap
    rw [hd, hb, h4, ho]
    omega

/-! ## The call -/

/-- **What `errNew`'s step takes of `ExecError::new`**: its contract with the stops `Stp`, for the program of the call, whose sites have the entry's bytes. -/
@[expose] def ErrNewAt (c : Call) (Stp : MachineState → Prop) : Prop :=
  ∀ σ m, ErrNewPre c.rt c.S σ m → reg m .rsi = c.prog → (∀ q, sitesFoot c.m0.dmem c.prog q → m.dmem.get? q = c.m0.dmem.get? q) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        ErrNewPost c.rt c.S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m st.data) ∨ Stp st) ⟨m, Kraken.label! SegWalk.execErrorNewLabel⟩

/-- **`errNew`'s step**: `ExecError::new`'s return at `errRet`, the error (`OutOfMemory`, or
`Witness` with its message) one word into the result, or a stop of the contract. -/
theorem errNew_step_of {Stp : MachineState → Prop} (hp : Placed code k) (he : Entry c) (hnew : ErrNewAt c Stp)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errRet (PR c) g' st') ∨ Stp st')
      st := by
  have hP : PE c g st.data := hA.p
  obtain ⟨σ', eb, hrt, hcase⟩ := hP.rt
  obtain ⟨hok, hcov, hrsp⟩ := ok_errNew
  obtain ⟨hrdi, hrcx, hrsi, hrdx, hw8⟩ := errNew_call
  refine At2.walk hp hA wErrNew ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := errNew.envAt k g st.data with hE
  have hfx := hA.fixed
  have hrs : errNew.rs = baseRs ++ [] := (List.append_nil _).symm
  have hW := callOk2_within hok
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have h17 : g 17 = c.fr.base := hfx.base_eq.trans rfl
  have hreg0 : E.regions[0]? = some (c.fr.base, frameSize + 8) := by
    rw [← h17]
    exact env_region0 hrs g st.data
  have hreg1 : E.regions[1]? = some (c.res, 296) := by
    show (errNew.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdi.idx, 296) = _
    rw [hfx.regs .rdi]
  have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
  have hb1 : E.base 1 = c.res := Env.base_eq hreg1
  have hb2 : E.base 2 = c.prog := by
    rw [Env.base_eq (show E.regions[2]? = some (g Reg64.rsi.idx, 216) from rfl), hfx.regs .rsi]
  -- Each region is clean: the entry's frame and arguments, the GOT slots at their labels. The
  -- runtime at the call is `σ'`, not the entry's, so its bytes are kept off them by `Clean`.
  have hcl : ∀ r b n, (errNew.regions g)[r]? = some (b, n) → c.fr.Clean b n := fun r b n hr => by
    have hreg : errNew.regions g = baseRs.map fun p => (g p.1, p.2) := by
      rw [Cut.regions]
      rfl
    rw [hreg] at hr
    simp only [baseRs, List.map_cons, List.map_nil] at hr
    have hgot : ∀ (l : Label) (j : Nat), baseLabels.lookup (gotLabel l) = some j →
        (errNew.envAt k g st.data).base j = gotAddr l :=
      fun l j h => hA.m.labels _ _ (by show errNew.labels.lookup _ = _; exact h)
    have hg : ∀ (l : Label) (j i : Nat), baseLabels.lookup (gotLabel l) = some j →
        (errNew.envAt k g st.data).regions[j]? = some (g i, 8) → g i = gotAddr l :=
      fun l j i hl hj => (Env.base_eq hj).symm.trans (hgot l j hl)
    have hmem := List.mem_of_getElem? hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h17]; exact he.ok.frame_clean
    · rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
    · rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
    · rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
    · rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
    · rw [hg "malloc" 5 18 (by decide) rfl]; exact he.ok.got_clean (by decide)
    · rw [hg "calloc" 6 19 (by decide) rfl]; exact he.ok.got_clean (by decide)
    · rw [hg "free" 7 20 (by decide) rfl]; exact he.ok.got_clean (by decide)
    · rw [hg "memcpy" 8 21 (by decide) rfl]; exact he.ok.got_clean (by decide)
    · rw [hg "bcmp" 9 22 (by decide) rfl]; exact he.ok.got_clean (by decide)
  -- The call's registers.
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = c.res + 8#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show E.base 1 + BitVec.ofInt 64 8 = _
    rw [hb1, show BitVec.ofInt 64 8 = 8#64 from rfl]
  have hcx : reg st1.data .rcx = c.fr.base + 1496#64 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx]
    show E.base 0 + BitVec.ofInt 64 1496 = _
    rw [hb0, show BitVec.ofInt 64 1496 = 1496#64 from rfl]
  have hsi : reg st1.data .rsi = c.prog := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show E.base 2 + BitVec.ofInt 64 0 = _
    rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hpc0 : u32Arg st1.data .rdx = 0 := by
    unfold u32Arg
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- The leaf writes the return address alone.
  have hs8 := hm.sameOutside_within hA.wf hw8
  have hframe : ∀ {o n v : Nat}, o + n ≤ frameSize + 8 → 8 ≤ o →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) n v →
      WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 o) n v :=
    fun {o n v} ho h8 hw => frame_word he hrs h17 hs8 ho (.inr h8) hw
  -- The fault's tag at `1496`, ghost 29.
  have htag : ∀ i < 4, st1.data.dmem.get? (c.fr.base + 1496#64 + BitVec.ofNat 64 i) =
      some (Sym.byteOf (g 29) i) := by
    intro i hi
    have hw : (⟨0, 1496, 4, .var 29⟩ : Write) ∈ errNew.S.known :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    have h := hA.m.known _ hw i hi
    dsimp only at h
    rw [show E.mem0 = st.data.dmem from rfl, hb0] at h
    have hF : frameSize = 2896 := rfl
    rw [addr_add2 c.fr.base 1496 i, hs8 _ (frame_out he hrs h17 (by omega) (.inr (by omega)))]
    exact h
  -- The read-only data, as at the entry.
  have hro : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ i < n,
      st1.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha i hi => area_leaf he hrs rfl hA hm hW ha hi
  have hro1 : ∀ {q : BitVec 64}, c.fr.Area q 1 → st1.data.dmem.get? q = c.m0.dmem.get? q :=
    fun {q} ha => by
      have h := hro ha 0 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hagS : ∀ q, sitesFoot c.m0.dmem c.prog q → st1.data.dmem.get? q = c.m0.dmem.get? q :=
    fun q hq => hro1 (he.sites.2 q hq)
  -- The precondition.
  have hrt1 : c.fr.RtNow σ' eb st1.data := rtNow_leaf hA hrt hm hW (frame_writes he rfl hA hrt)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hdf1 : st1.data.df = false := hm.df.trans hP.df
  have halign : (rspOf st1.data).toNat % 16 = 8 := by
    obtain ⟨h1, -, h4, -⟩ := stack_facts he
    have ha := he.align
    have hF : frameSize = 2896 := rfl
    rw [hrsp1, h4]
    omega
  have hcf : c.fr.Clean (c.fr.base + BitVec.ofNat 64 1496) 72 :=
    he.ok.frame_clean.sub (show 1496 + 72 ≤ frameSize + 8 by decide) (by decide)
  have hPc : ErrNewPre c.rt c.S σ' st1.data := by
    unfold ErrNewPre
    rw [hdi, hcx, hsi]
    refine ⟨hpre, hdf1, halign, outOk_res he hrt1.own hrsp1 hkm, (hcf.mapped hkm),
      ⟨hcf.1, ?_, fun i hi => Fr.not_own_clean hrt1.own hcf hi⟩, ?_,
      he.sites.1.of_foot hagS, fun q hq => ?_, ⟨fun p hp i hi => ?_, fun r hr =>
        constArea_area he hrt1.own hrsp1 (he.errAreas r hr)⟩⟩
    · obtain ⟨h1, h2, h4, hb⟩ := stack_facts he
      have ho := frame_off he (o := 1496) (by decide)
      unfold Apart
      right
      rw [hrsp1, hb, ho]
      omega
    · have hap : Apart c.fr.base (frameSize + 8) c.res 296 := he.ok.area_frame he.res
      have hnw : NoWrap c.res 296 := he.res.2.1
      have ho := frame_off he (o := 1496) (by decide)
      have hr8 : (c.res + 8#64).toNat = c.res.toNat + 8 := by
        unfold NoWrap at hnw
        exact toNat_add_ofNat _ _ (by omega)
      have hF : frameSize = 2896 := rfl
      show Apart (c.fr.base + 1496#64) 72 (c.res + 8#64) 104
      unfold Apart at hap ⊢
      rw [ho, hr8]
      omega
    · have h0 := area_off he hrt1.own hrsp1 (he.sites.2 q (sitesFoot_of_agree hagS hq))
        (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    · rw [hro (he.errAreas (addrOf p.1, p.2.length) (List.mem_map.mpr ⟨p, hp, rfl⟩) :
        c.fr.Area (addrOf p.1) p.2.length) i hi]
      exact he.errBytes p hp i hi
  -- The call, then `errRet`.
  refine (At2.callS (Stp := Stp) (B := errRet) (P' := PR c) (H' := heap c) hA hm hpc (Pc := fun m ↦ m = st1.data)
    (fun _ h ↦ h ▸ hnew σ' st1.data hPc hsi hagS) rfl rfl (σ := []) (res := []) (resM := []) (p := 10) (lim := lim0) (clim := [(1, 8, 112)])
    (cp := []) (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hok fun st2 hq => ?_).mono
    fun _ h => h.elim (fun h => .inl ⟨_, h⟩) .inr
  obtain ⟨hdf2, σ'', eb', hpost, hno, hnewe, hls, hha, hh⟩ := hq
  rw [hdi] at hpost hno hnewe
  rw [hpc0] at hnewe
  have hnewe' : NewErrAt st2.data.dmem (c.res + 8#64)
      (fun i ↦ st1.data.dmem.get? (c.fr.base + 1496#64 + BitVec.ofNat 64 i)) 0 eb' := by
    rw [← hcx]; exact hnewe
  have hG : ∀ q, InRange (c.res + 8#64) errBytes q → ¬σ''.own q :=
    fun q hq => hno q ⟨_, List.mem_singleton_self _, hq⟩
  have hrt2 : c.fr.RtNow σ'' (eb' ++ eb) st2.data := RtNow.fresh he.ok hrt1 hkm hpost hG hls hha hh
  have hnw : NoWrap c.res 296 := he.res.2.1
  have hr8 : (c.res + 8#64).toNat = c.res.toNat + 8 := by
    unfold NoWrap at hnw
    exact toNat_add_ofNat _ _ (by omega)
  have hce := Fr.callEff_gift he.ok hrt1 hrsp1 hkm hpost (E := E) (B := errRet)
    (g' := gC [] [] [] E st2.data) (p := 10) (clim := [(1, 8, 112)])
    (fun a ha => by
      have hn : NoWrap (c.res + 8#64) 104 := by unfold NoWrap at hnw ⊢; rw [hr8]; omega
      have ha' : InRange (c.res + 8#64) 104 a := ha
      rw [inRange_iff hn, hr8] at ha'
      exact ⟨(1, 8, 112), List.mem_singleton_self _, c.res, 296, hreg1, by dsimp only; omega,
        by dsimp only; omega⟩)
    (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi => ⟨Fr.not_own_clean hrt1.own (hcl r b n hr) hi,
      fun h => hA.outer r b n hr (by simp [errNew]) i hi (he.ok.scratch_out hrsp1 h)⟩)
  -- The error's tag, and its message.
  obtain ⟨cap, ptr, hw1, hcap, hw2, heb', hcopy, hwpc⟩ := hnewe'
  have hcopy' : ∀ i < 72, st2.data.dmem.get? (c.res + 8#64 + BitVec.ofNat 64 (24 + i)) =
      st1.data.dmem.get? (c.fr.base + 1496#64 + BitVec.ofNat 64 i) := hcopy
  have hcp : ∀ o, o < 72 → st2.data.dmem.get? (c.res + 8#64 + BitVec.ofNat 64 (24 + o)) =
      st1.data.dmem.get? (c.fr.base + BitVec.ofNat 64 (1496 + o)) := fun o ho => by
    rw [hcopy' o ho, addr_add2 c.fr.base 1496 o]
  have hmove : ∀ {o v : Nat}, o + 8 ≤ 72 →
      WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 (1496 + o)) 8 v →
      WordAt st2.data.dmem (c.res + 8#64 + BitVec.ofNat 64 (24 + o)) 8 v :=
    fun {o v} ho hw => wordAt_move hw fun i hi => by
      rw [addr_add2 (c.res + 8#64) (24 + o) i, addr_add2 c.fr.base (1496 + o) i,
        show 24 + o + i = 24 + (o + i) by omega,
        show 1496 + o + i = 1496 + (o + i) by omega]
      exact hcp (o + i) (by omega)
  have hnewr : ∀ f : ProverAsm.Model.Execute.Fault, BitVec.ofNat 64 (faultTag f) = g 29 →
      NewErrAt st2.data.dmem (c.res + 8#64)
        (fun i ↦ st1.data.dmem.get? (c.fr.base + 1496#64 + BitVec.ofNat 64 i)) 0 eb' ∧
      ∀ i < 4, st1.data.dmem.get? (c.fr.base + 1496#64 + BitVec.ofNat 64 i) = tagBytes f i :=
    fun f hf => ⟨⟨cap, ptr, hw1, hcap, hw2, heb', hcopy, hwpc⟩, fun i hi => by
      rw [htag i hi, ← hf]
      rfl⟩
  refine ⟨hce, fun x hx => (by cases hx), fresh2_none (B := errRet) (p := 10) (by decide),
    fun q hq => (by cases hq), fun q hq => (by cases hq), fun a ha => ?_, hdf2, σ'', eb' ++ eb, ?_⟩
  · exact ha.elim (fun h => .inl (covered_all (gC_gok [] [] [] E st2.data) hcov h))
      fun h => .inr (.inl h)
  rcases hcase with ⟨h29, hmf, rfl⟩ | ⟨h29, hmf, htw, hns⟩
  · obtain ⟨hn1, hn2⟩ := hnewr .outOfMemory (by rw [h29]; rfl)
    refine ⟨⟨0, .outOfMemory⟩, hrt2, .inl ⟨rfl, hmf⟩, eb', _, hn1, hn2, ?_⟩
    exact List.append_nil _
  · obtain ⟨hn1, hn2⟩ := hnewr (.witness .givenTwice) (by rw [h29]; rfl)
    refine ⟨⟨0, .witness .givenTwice⟩, hrt2, .inr ⟨rfl, hmf, htw⟩, eb', _, hn1, hn2, ?_⟩
    show ∃ sb, NewStringAt st2.data.dmem (c.res + 8#64 + 32#64) sb ∧ eb' ++ eb = eb' ++ sb
    refine ⟨eb, ?_, rfl⟩
    -- The message's `String`, from `1504` in the frame to `32` in the error.
    obtain ⟨scap, sptr, hs1, hscap, hs2, hseb⟩ := hns
    have hs1' : WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 (1496 + 8)) 8 scap :=
      hframe (by decide) (by decide) hs1
    have hs2' : WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 (1496 + 16)) 8 sptr :=
      hframe (by decide) (by decide) (by
        rw [show c.fr.base + BitVec.ofNat 64 (1496 + 16) = c.fr.base + 1504#64 + 8#64 by
          rw [BitVec.add_assoc]; rfl]
        exact hs2)
    refine ⟨scap, sptr, ?_, hscap, ?_, hseb⟩
    · rw [show c.res + 8#64 + 32#64 = c.res + 8#64 + BitVec.ofNat 64 (24 + 8) from rfl]
      exact hmove (by decide) hs1'
    · rw [show c.res + 8#64 + 32#64 + 8#64 = c.res + 8#64 + BitVec.ofNat 64 (24 + 16) by
        rw [BitVec.add_assoc (c.res + 8#64)]; rfl]
      exact hmove (by decide) hs2'

/-- **`errNew`'s step** from the contract of `ExecError::new` that may stop at each allocation failure's entry. -/
theorem errNew_step (hp : Placed code k) (he : Entry c) (hnew : ExecErrorNewAllocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errRet (PR c) g' st') ∨ ProverAsm.Statement.AtAllocFailure st')
      st :=
  errNew_step_of hp he (fun σ m hm _ _ ↦ hnew σ m hm) hA

end

end ProverX64V3Clmul.Execute.ExecOnce
