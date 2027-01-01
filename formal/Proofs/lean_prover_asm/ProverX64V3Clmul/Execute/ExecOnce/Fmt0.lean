module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps0
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `execute_once` (x86-64): `cmp`'s step, the call of `format_inner`

When entry `j`'s name is entry `i`'s (`bcmp`'s result zero), the walk from `cmp` calls
`format_inner` for `format!("witness stream `{}` given twice", name)` (directive 72): RDI the
`String` at frame offset `1504`, RSI the template, RDX one argument at `808` (entry `i`'s address,
whose first 24 bytes are the name's `String`, and `<String as Display>::fmt`).

- `fmt_leaf`: the call's precondition (`TwiceFormatPre`), then the cut `fmt` with the message's
  `String` (`PF`), or a stop;
- `cmp_step`: `cmp`'s four leaves.

`TwiceFormatSpec`, `format_inner`'s contract on this template, is a hypothesis of `fmt_leaf` and
`cmp_step` only, an instance of the one contract `FormatInnerSpec` (`Execute/FormatOf.lean`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap NotOwned)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (formatInnerLabel ReadOk OutOk SiteFormatPost NewStringAt)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

public section

variable [Host] {k : Nat} {c : Call}

/-! ## Arithmetic -/

omit [Host] in
/-- `(x + 2 x) << 4` is `48 x`. -/
theorem off48' (x : BitVec 64) : (x + x * 2#64) <<< 4 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- Entry `i`'s address as the walk forms it (`entI`), evaluated. -/
theorem entI_eval (env : Env) :
    entI.eval env = env.vars Reg64.rdx.idx + BitVec.ofNat 64 (48 * (env.vars 23).toNat) := by
  simp only [entI, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, off48']
  exact BitVec.add_comm _ _

omit [Host] in
/-- A 32-bit value zero-extended and cut back to 32 bits. -/
theorem low_ext32 (y : BitVec 32) : low .W32 (ext .W32 y) = y := by
  show (y.setWidth 64).setWidth 32 = y
  apply BitVec.eq_of_toNat_eq
  have h := y.isLt
  have h' : y.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt h]

/-! ## The frame, the stack and the `String` at `1504` -/

/-- The entry's stack, as numbers. -/
theorem stack_facts (he : Entry c) :
    c.S + frameSize ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
      c.fr.base.toNat = (rspOf c.m0).toNat - frameSize ∧
      (c.fr.base - BitVec.ofNat 64 c.S).toNat = c.fr.base.toNat - c.S := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have hbs : c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) :=
    he.ok.base_sub
  have h3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
      (rspOf c.m0).toNat - (c.S + frameSize) := h3
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := h4
  have h1' : c.S + frameSize ≤ (rspOf c.m0).toNat := h1
  refine ⟨h1', h2, h4', ?_⟩
  rw [hbs, h3', h4']
  omega

/-- A frame offset, as a number. -/
theorem frame_off (he : Entry c) {o : Nat} (ho : o < frameSize + 8) :
    (c.fr.base + BitVec.ofNat 64 o).toNat = c.fr.base.toNat + o := by
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  unfold NoWrap at hfn
  exact toNat_add_ofNat _ _ (by omega)

/-- A byte of the `String` at `1504` is a frame byte, `1504` to `1528` above the frame's base. -/
theorem out_frame (he : Entry c) {x : BitVec 64} (h : InRange (c.fr.base + 1504#64) 24 x) :
    InRange c.fr.base (frameSize + 8) x ∧ c.fr.base.toNat + 1504 ≤ x.toNat ∧
      x.toNat < c.fr.base.toNat + 1528 := by
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have ho := frame_off he (o := 1504) (by decide)
  have hF : frameSize = 2896 := rfl
  unfold NoWrap at hfn
  rw [inRange_iff (by rw [ho]; omega), ho] at h
  rw [inRange_iff hfn]
  omega

/-- **Frame bytes from `8` up, below the `String` at `1504`**, are a `format_inner` call's to read
from the frame's base. -/
theorem readOk_frame (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} (hd : rspOf d = c.fr.base) (hk : c.fr.Keeps d) {o n : Nat}
    (h8 : 8 ≤ o) (hon : o + n ≤ 1504) (hn : 0 < n) :
    ReadOk σ' d c.S (c.fr.base + 1504#64) (c.fr.base + BitVec.ofNat 64 o, n) := by
  have hF : frameSize = 2896 := rfl
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 o) n :=
    he.ok.frame_clean.sub (show o + n ≤ frameSize + 8 by omega) hn
  obtain ⟨h1, h2, h4, hb⟩ := stack_facts he
  have hx : ∀ i, i < n →
      (c.fr.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.fr.base.toNat + (o + i) :=
    fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, frame_off he (by omega)]
  unfold ReadOk
  dsimp only
  refine ⟨(hc.mapped hk), hc.1, fun i hi => ⟨Fr.not_own_clean hown hc hi, fun hs => ?_,
    fun hs => ?_⟩⟩
  · unfold scratchRet at hs
    rw [hd, inRange_iff (by rw [hb]; omega), hb, hx i hi] at hs
    omega
  · have := (out_frame he hs).2.1
    rw [hx i hi] at this
    omega

omit [Host] in
/-- The stack below RSP, `s` bytes and the return address, does not wrap: as numbers, so that `omega`
sees no frame's terms. -/
theorem stack_noWrap_nat {r s : Nat} (h1 : s ≤ r) (h2 : r + 8 ≤ 2 ^ 64) :
    r - s + (s + 8) ≤ 2 ^ 64 := by
  omega

/-- **A read-only area** (its first `n'` bytes) is a `format_inner` call's to read from the frame's
base. -/
theorem readOk_area (he : Entry c) {d : MachineData} (hd : rspOf d = c.fr.base)
    (hk : c.fr.Keeps d) {a : BitVec 64} {n n' : Nat} (ha : c.fr.Area a n) (hn : n' ≤ n) :
    ReadOk c.σ d c.S (c.fr.base + 1504#64) (a, n') := by
  obtain ⟨h1, h2, -, -⟩ := stack_facts he
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
    have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
        (rspOf c.m0).toNat - (c.S + frameSize) := he.ok.rsp_toNat.2.2.1
    unfold NoWrap
    rw [h3]
    exact stack_noWrap_nat h1 h2
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  unfold ReadOk
  dsimp only
  refine ⟨fun i hi => ha.mapped hk i (by omega),
    by have := ha.2.1; unfold NoWrap at this ⊢; omega,
    fun i hi => ⟨ha.2.2.2 i (by omega), fun hs => ?_, fun hs => ?_⟩⟩
  · exact Apart.not_inRange (Apart.symm' ha.2.2.1) ha.2.1 hstk (by omega) (he.ok.scratch_sub hd hs)
  · exact Apart.not_inRange (Apart.symm' (he.ok.area_frame ha)) ha.2.1 hfn (by omega)
      (out_frame he hs).1

/-- **The `String` at `1504`** is a `format_inner` call's result, from the frame's base. -/
theorem outOk_frame (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} (hd : rspOf d = c.fr.base) (hk : c.fr.Keeps d) :
    OutOk σ' d c.S (c.fr.base + 1504#64) 24 := by
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 1504) 24 :=
    he.ok.frame_clean.sub (show 1504 + 24 ≤ frameSize + 8 by decide) (by decide)
  obtain ⟨h1, -, h4, hb⟩ := stack_facts he
  have ho := frame_off he (o := 1504) (by decide)
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  refine ⟨(hc.mapped hk), hc.1, fun p ⟨r, hr, hp⟩ => ?_, fun l hl i hi hin => ?_, ?_⟩
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hp
    exact Fr.not_own_clean hown hc hi
  · exact Apart.not_inRange (Apart.symm' (he.ok.frame_got hl)) (he.ok.2.2.2.2.1.1 l hl).2.1 hfn hi
      (out_frame he hin).1
  · unfold Apart
    right
    rw [hd, hb, ho]
    omega

/-! ## The runtime after `format_inner` -/

/-- **The runtime after a call that hands out the blocks `eb`** from `d1`, the function's blocks
`bl`: its post (`RtPost`, the bytes `G` it is given none of the runtime's after), the live blocks
`σ'`'s and `eb`, each of `eb` handed out, the hole left alone. -/
theorem RtNow.fresh {f : Fr} (he : f.Ok) {σ' σ'' : RtState} {bl : List Region}
    {d1 d2 : MachineData} (hrt : f.RtNow σ' bl d1) (hk : f.Keeps d1) {S : Nat}
    {G : BitVec 64 → Prop} (hpost : RtPost f.rt S σ' σ'' G d1 d2) (hG : ∀ q, G q → ¬σ''.own q)
    {eb : List Region} (hls : LiveSwap σ' σ'' [] eb) (hha : HandedAll S σ' σ'' d1 d2 eb)
    (hh : HoleKept d1 d2) : f.RtNow σ'' (eb ++ bl) d2 := by
  have hown : ∀ q, σ''.own q → f.Heapish q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact Fr.Keeps.heapish hk h
    · exact absurd hq (hG q h)
  refine ⟨hpost.rtAt, hown, fun b => ?_, fun b hb => ?_,
    hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  · rw [hls b, hrt.live b, List.mem_append]
    constructor
    · rintro (⟨h | h, -⟩ | h)
      · exact .inl (.inr h)
      · exact .inr h
      · exact .inl (.inl h)
    · rintro ((h | h) | h)
      · exact .inr h
      · exact .inl ⟨.inl h, fun h => nomatch h⟩
      · exact .inl ⟨.inr h, fun h => nomatch h⟩
  · rw [List.mem_append] at hb
    rcases hb with hb | hb
    swap
    · obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
      have hbl : b ∈ σ''.live := (hls b).2 (.inl ⟨(hrt.live b).2 (.inl hb), fun h => nomatch h⟩)
      exact ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi =>
        ⟨(h3 i hi).1, hpost.2.2.1.1 b hbl i hi, (h3 i hi).2.2⟩⟩
    obtain ⟨h1, h2, h3⟩ := hha b hb
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := h3 i hi
    have hh' : f.Heapish (b.1 + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact Fr.Keeps.heapish hk h
      · exact h.elim
    exact ⟨hh'.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh'⟩

/-! ## The call -/

/-- **`format_inner`'s call from `cmp`**: entry `j`'s name is entry `i`'s (`bcmp`'s result zero, ghost
29); the message `format!("witness stream `{}` given twice", name)` a new `String` at `1504`, at
the cut `fmt` (`PF`), or an allocation failure, for a name given twice. -/
theorem fmt_leaf (he : Entry c) (hfmt : TwiceFormatSpec c.rt c.S) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : AtC k c cmp (PC c) g st)
    (hm : Match (cmp.envAt k g st.data) wCmp.S2 st1.data)
    (hpc : Stop.Ok (cmp.envAt k g st.data) k st1 (.call formatInnerLabel 72))
    (hc : ((SBool.cmp .eq .W32 (.bin .and .W32 (.var 29) (.var 29)) (.lit 0)).not).eval
      (cmp.envAt k g st.data) = false) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtC k c fmt (PF c) g' st2) ∨ c.GivenTwice ∧ ProverAsm.Statement.AtAllocFailure st2) st1 := by
  have hC : PC c g st.data := hA.p
  set E := cmp.envAt k g st.data with hE
  obtain ⟨-, -, -, hok⟩ := ok_cmp
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hw808, hw816, hcov⟩ := fmt_call
  have hfx := hA.fixed
  have hi := hC.lt
  have hi' : (g 23).toNat < c.names.length := hi
  have hjl := hC.jlt
  have hrs : cmp.rs = baseRs ++ (winRs 25 ++ winRs 27) := List.append_assoc _ _ _
  have hW := callOk2_within hok
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have h17 : g 17 = c.fr.base := hfx.base_eq.trans rfl
  have hreg0 : E.regions[0]? = some (c.fr.base, frameSize + 8) := by
    rw [← h17]
    exact env_region0 hrs g st.data
  have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
  -- The call's registers.
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = c.fr.base + 1504#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show E.base 0 + BitVec.ofInt 64 1504 = _
    rw [hb0, show BitVec.ofInt 64 1504 = 1504#64 from rfl]
  have hdx : reg st1.data .rdx = c.fr.base + 808#64 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show E.base 0 + BitVec.ofInt 64 808 = _
    rw [hb0, show BitVec.ofInt 64 808 = 808#64 from rfl]
  have hsi : reg st1.data .rsi = addrOf twiceTemplateLabel := hm.regs .rsi _ hrsi
  -- The names are equal: some name is given twice.
  have hsw : (g 29).setWidth 32 = 0 := by
    have h1 : (low .W32 (BinOp.apply .and .W32 (E.vars 29) (E.vars 29)) ==
        low .W32 (BitVec.ofNat 64 0)) = true := by
      simpa only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_false'] using hc
    rw [show E.vars 29 = g 29 from rfl] at h1
    simp only [BinOp.apply, BitVec.and_self, low_ext32, beq_iff_eq] at h1
    exact h1.trans (by decide)
  have hnm := hC.cmp.1 hsw
  have htw : c.GivenTwice := by
    have hj : (g 26).toNat / 48 < c.names.length := by omega
    refine ⟨(g 23).toNat, hi, (g 26).toNat / 48, by omega, ?_⟩
    have e1 : c.names[(g 26).toNat / 48]? = some (c.nm ((g 26).toNat / 48)) := by
      simp only [Call.nm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have e2 : c.names[(g 23).toNat]? = some (c.nm (g 23).toNat) := by
      simp only [Call.nm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some]
    rw [e1, e2, hnm]
  -- The argument: entry `i`'s address at `808`, the formatter at `816`.
  have h808 : WordAt st1.data.dmem (c.fr.base + 808#64) 8 (c.entryAt (g 23).toNat).toNat := by
    have h := ProverX64V3Clmul.Hints.wordAt_of_kword
      (hm.bytesAt_write hreg0 (o := 808) (n := 8) (by decide) hw808)
    rw [entI_eval, show E.vars Reg64.rdx.idx = c.wit from hfx.regs .rdx,
      show E.vars 23 = g 23 from rfl] at h
    exact h
  have h816 : WordAt st1.data.dmem (c.fr.base + 808#64 + 8#64) 8
      (addrOf stringDisplayLabel).toNat := by
    rw [show c.fr.base + 808#64 + 8#64 = c.fr.base + BitVec.ofNat 64 816 by
      rw [BitVec.add_assoc]; rfl]
    exact ProverX64V3Clmul.Hints.wordAt_of_kword
      (hm.bytesAt_write hreg0 (o := 816) (n := 8) (by decide) hw816)
  -- The template and entry `i`'s name, as at the entry.
  have htm : BytesAt st1.data.dmem (addrOf twiceTemplateLabel) twiceTemplateBytes := fun t ht => by
    rw [area_leaf he hrs rfl hA hm hW he.tmpl.1 ht]
    exact he.tmpl.2 t ht
  have hia := (he.wit _ hi).1
  obtain ⟨⟨p, hwp, hwl, -, -⟩, harea⟩ := he.names _ hi
  have hent : ∀ {o v : Nat}, o + 8 ≤ 48 →
      WordAt c.m0.dmem (c.entryAt (g 23).toNat + BitVec.ofNat 64 o) 8 v →
      WordAt st1.data.dmem (c.entryAt (g 23).toNat + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw => hw.of_agree fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact area_leaf he hrs rfl hA hm hW hia (by omega)
  have hq : WordAt st1.data.dmem (c.entryAt (g 23).toNat + 8#64) 8 p.toNat :=
    hent (o := 8) (by decide) hwp
  have hl : WordAt st1.data.dmem (c.entryAt (g 23).toNat + 16#64) 8
      c.names[(g 23).toNat].utf8ByteSize := by
    have e : c.entryAt (g 23).toNat + 16#64 = c.entryAt (g 23).toNat + 8#64 + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    refine hent (o := 16) (by decide) ?_
    rw [show c.entryAt (g 23).toNat + BitVec.ofNat 64 16 = c.entryAt (g 23).toNat + 8#64 + 8#64
      from e]
    exact hwl
  -- The precondition.
  have hrt1 : c.fr.RtNow c.σ [] st1.data := rtNow_leaf hA hC.rt hm hW (frame_writes he rfl hA hC.rt)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  -- `format_inner`'s constants, as at the entry.
  have hdg : c.fr.Area (addrOf fmtDigitsLabel) fmtDigits.length :=
    he.errAreas _ (List.mem_map_of_mem fmtDigits_mem)
  have hvt : c.fr.Area (addrOf strWriteVtLabel) strWriteVtBytes.length :=
    he.errAreas _ (List.mem_map_of_mem strWriteVt_mem)
  have hfc : FmtConstsAt st1.data.dmem := .of_bytes
    (fun t ht => by
      rw [area_leaf he hrs rfl hA hm hW hdg ht]
      exact he.errBytes _ fmtDigits_mem t ht)
    (fun t ht => by
      rw [area_leaf he hrs rfl hA hm hW hvt ht]
      exact he.errBytes _ strWriteVt_mem t ht)
  have hdf1 : st1.data.df = false := hm.df.trans hC.df
  have halign : (rspOf st1.data).toNat % 16 = 8 := by
    obtain ⟨h1, -, h4, -⟩ := stack_facts he
    have ha := he.align
    have hF : frameSize = 2896 := rfl
    rw [hrsp1, h4]
    omega
  have heven : (c.fr.base + 808#64).toNat % 2 = 0 := by
    have ha := halign
    rw [hrsp1] at ha
    rw [show (c.fr.base + 808#64).toNat = c.fr.base.toNat + 808 from
      frame_off he (o := 808) (by decide)]
    omega
  have hPc : TwiceFormatPre c.rt c.S c.σ st1.data := by
    dsimp only [TwiceFormatPre]
    rw [hdi, hsi, hdx]
    refine ⟨(c.entryAt (g 23).toNat).toNat, p.toNat, c.names[(g 23).toNat].utf8ByteSize, hpre,
      hdf1, halign, heven, rfl, htm, h808, h816, ?_, ?_, he.nameLen _ hi,
      outOk_frame he hrt1.own hrsp1 hkm, hfc, ?_⟩
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hl
    · intro r hr
      simp only [fmtConstRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact readOk_area he hrsp1 hkm he.tmpl.1 le_rfl
      · exact readOk_frame he hrt1.own hrsp1 hkm (o := 808) (n := 16) (by decide) (by decide)
          (by decide)
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact readOk_area he hrsp1 hkm hia (by decide)
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hna := harea p hwp
        rcases Nat.eq_zero_or_pos c.names[(g 23).toNat].utf8ByteSize with h0 | h0
        · rw [h0]
          exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), by unfold NoWrap; have := p.isLt; omega,
            fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        · exact readOk_area he hrsp1 hkm (hna.2 h0) le_rfl
      · exact readOk_area he hrsp1 hkm hdg (Nat.le_of_eq fmtDigits_length.symm)
      · exact readOk_area he hrsp1 hkm hvt (Nat.le_of_eq strWriteVtBytes_length.symm)
  -- The call, then `fmt`.
  refine (At2.callS (Stp := ProverAsm.Statement.AtAllocFailure) (B := fmt) (P' := PF c) (H' := heap c) hA hm hpc (hfmt c.σ) hPc
    rfl (σ := []) (res := []) (resM := []) (p := 10) (lim := lim0) (clim := [(0, 1504, 1528)])
    (cp := []) (Rc := c.fr.rtFoot c.σ st1.data fun _ ↦ False) hok fun st2 hq => ?_).mono
    fun _ h => h.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨htw, h⟩
  obtain ⟨hdf2, σ'', eb, hpost, hno, hns, hls, hha, hh⟩ := hq
  rw [hdi] at hpost hno hns
  have hG : ∀ q, InRange (c.fr.base + 1504#64) 24 q → ¬σ''.own q :=
    fun q hq => hno q ⟨_, List.mem_singleton_self _, hq⟩
  have hrt2 : c.fr.RtNow σ'' eb st2.data := by
    have h := RtNow.fresh he.ok hrt1 hkm hpost hG hls hha hh
    rwa [List.append_nil] at h
  have hce := Fr.callEff_gift he.ok hrt1 hrsp1 hkm hpost (E := E) (B := fmt)
    (g' := gC [] [] [] E st2.data) (p := 10) (clim := [(0, 1504, 1528)])
    (fun a ha => ⟨(0, 1504, 1528), List.mem_singleton_self _, c.fr.base, frameSize + 8, hreg0,
      (out_frame he ha).2.1, (out_frame he ha).2.2⟩)
    (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi => ⟨fun h => hA.outer r b n hr (by simp [cmp]) i hi (.inl h),
      fun h => hA.outer r b n hr (by simp [cmp]) i hi (he.ok.scratch_out hrsp1 h)⟩)
  refine ⟨hce, fun x hx => (by cases hx), fresh2_none (B := fmt) (p := 10) (by decide),
    fun q hq => (by cases hq), fun q hq => (by cases hq), fun a ha => ?_, ?_⟩
  · exact ha.elim (fun h => .inl (covered_all (gC_gok [] [] [] E st2.data) hcov h))
      fun h => .inr (.inl h)
  · exact ⟨hdf2, hC.mf, htw, σ'', eb, hrt2, hns⟩

/-- **`cmp`'s step**: `ok`, `headI` at `i + 1`, `headJ` at `j + 1`, `format_inner`'s return at
`fmt`, or a stop. -/
theorem cmp_step (hp : Placed code k) (he : Entry c) (hfmt : TwiceFormatSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c cmp (PC c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      (∃ g', AtC k c fmt (PF c) g' st') ∨ c.GivenTwice ∧ ProverAsm.Statement.AtAllocFailure st') st := by
  have hC : PC c g st.data := hA.p
  have hJ : PJ c g st.data := hC.toPJ
  obtain ⟨hk0, hk1, hk2, -⟩ := ok_cmp
  have hne : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 29) (.var 29)) (.lit 0)).not.eval
      (cmp.envAt k g st.data) = true → c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat := by
    intro h heq
    have h0 := hC.cmp.2 heq
    have h1 : (low .W32 (BinOp.apply .and .W32 ((cmp.envAt k g st.data).vars 29)
        ((cmp.envAt k g st.data).vars 29)) == low .W32 (BitVec.ofNat 64 0)) = false := by
      simpa only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_true'] using h
    rw [show (cmp.envAt k g st.data).vars 29 = g 29 from rfl] at h1
    have h0' : low .W32 (g 29) = 0 := h0
    simp only [BinOp.apply, BitVec.and_self, h0'] at h1
    revert h1
    decide
  refine At2.walk hp hA wCmp ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_iff_eq] at c1 c2
    exact .done _ (.inl ⟨_, to_ok he rfl rfl hA hJ (hne c3) hm hpc hk0 c1 c2⟩)
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c1
    rw [cmpEq, beq_iff_eq] at c2
    exact .done _ (.inr (.inl ⟨_, to_headI he rfl rfl hA hJ (hne c3) hm hpc hk1 c1 c2⟩))
  · obtain ⟨c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c2
    exact .done _ (.inr (.inr (.inl ⟨_, to_headJ he rfl rfl hA hJ (hne c3) hm hpc hk2 c2⟩)))
  · obtain ⟨c1, -⟩ := hc
    exact (fmt_leaf he hfmt hA hm hpc c1).mono fun _ h =>
      h.elim (fun h => .inr (.inr (.inr (.inl h)))) fun h => .inr (.inr (.inr (.inr h)))

end

end ProverX64V3Clmul.Execute.ExecOnce
