module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowRun
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PutStart
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PcWalks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.FpWalks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Pc`'s and `Fp`'s put

From `put`'s entry (`pcOut`, `fpOut`) with `g_note(k)`, `g_pow(k)` done (`POut`), `put(a2, g^k)`
(`Write.PutStart`'s copy) to the bumps' entry (8317) with `BumpsPre` at `powPut`:

- `Mid` at `put`'s entry (`Deref.Mid.of_step` across the write's steps so far), whose step's
  witnesses are the put piece's context;
- the put piece's entry facts (`StartAt`) from the cut;
- `Mid` after the put, and the bumps' words and registers from the put's exit cut (`pow_tail`);
- `pc_write`, `fp_write`: each mode from the write's entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PX AtP LPre WalksL)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM LeanVM.Parameters
open LeanVM.Semantics (DerefMode)

public section

/-! ## The cuts' facts -/

/-- The put's exit, the same cut for both copies. -/
theorem exit_eq (P : PutIx) : (putCuts P).exit = mkPut 8317 PutKit.rs keptR putWords := rfl

theorem exit_facts : (mkPut 8317 PutKit.rs keptR putWords).S.reg .rsp = some (.ptr 0 8) ∧
    (mkPut 8317 PutKit.rs keptR putWords).S.reg .r15 = some (.var 15) ∧
    (mkPut 8317 PutKit.rs keptR putWords).S.reg .r12 = some r12S ∧
    (mkPut 8317 PutKit.rs keptR putWords).S.reg .r14 = some r14S ∧
    (⟨0, 40, 8, .var 63⟩ : Write) ∈ (mkPut 8317 PutKit.rs keptR putWords).words ∧
    (⟨0, 32, 8, .var 56⟩ : Write) ∈ (mkPut 8317 PutKit.rs keptR putWords).words ∧
    (⟨0, 56, 8, .var 56⟩ : Write) ∈ (mkPut 8317 PutKit.rs keptR putWords).words ∧
    (mkPut 8317 PutKit.rs keptR putWords).dirty.all DirtyOk = true := by decide +kernel

/-- `put`'s entry's cut: RSP, R13 `g^k`, RDI the segment, R15; the frame's words the put reads;
its dirty ranges. -/
structure OutCut (B : Cut2) : Prop where
  rs : B.rs = rsW
  rsp : B.S.reg .rsp = some (.ptr 0 8)
  r13 : B.S.reg .r13 = some (.var 61)
  rdi : B.S.reg .rdi = some (.ptr 1 0)
  r15 : B.S.reg .r15 = some (.var 15)
  w0 : (⟨0, 8, 8, .ptr 1 0⟩ : Write) ∈ B.words
  w32 : (⟨0, 40, 8, .var 63⟩ : Write) ∈ B.words
  w24 : a3Word ∈ B.words
  w48 : (⟨0, 56, 8, .var 56⟩ : Write) ∈ B.words
  dirty : B.dirty.all DirtyOk = true

theorem pcOut_ok : OutCut pcOut := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem fpOut_ok : OutCut fpOut ∧ fpOut.S.reg .rsi = some (.var 63) := by
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

end

public section

variable [Host] {E : RunCfg} {k : Nat} {W : WCtx}

/-- **A frame word a cut knows** (region 0, from `R - 8`), at `R + o`. -/
theorem frame_wordP {X : PCtx} {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = PutKit.rs ++ rest)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {m0 : MachineData} {O : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 8 O Hh B P g st) (hg : Gh X g) {o n : Nat} {v : Sym}
    (hw : ⟨0, o + 8, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem (X.d.R + BitVec.ofNat 64 o) n x := by
  have := PutKit.cut_word hA hw hx hxn
  rwa [(PutKit.base_rs (k := k) hrs).1, hg.base, FrameAddress.sub8_add _ (o + 8) (by omega),
    Nat.add_sub_cancel] at this

omit [Host] in
/-- A word's low 4 bytes. -/
theorem wordAt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordAt d a 4 (v % 2 ^ 32) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, show (8 : Nat) = 4 + 4 from rfl, ProverX64V3Clmul.Pool.GPowers.wordOf_add,
    show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by
      have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d a 4
      simpa using this)]

/-- **The put piece's context** at `put`'s entry `m`, its machine's runtime `σ'`, tables `h'`,
`TABLE` `tb'`: the cell `a2`, the word `g^k`, the copy's ghosts. -/
def putX (W : WCtx) (σ' : RtState) (h' : SegHdrs) (tb' : Option GPowHdr) (m : MachineData)
    (j : Nat) : PCtx :=
  ⟨W.c.toHCtx.at σ' h' (powOf W.s j).2 tb' m, W.a2, ofK (powOf W.s j).1, putEx W.a3 W.v32⟩

theorem a2_lt (H : WPre W) : W.a2 < 2 ^ 28 := by
  have := H.pre.a2Lt; unfold maxCells at this; exact this

theorem a3_lt (H : WPre W) : W.a3 < 2 ^ 28 := by
  have := H.pre.a3Lt; unfold maxCells at this; exact this

omit [Host] in
theorem powPut_eq (s : SegMem GPow) (j a2 : Nat) :
    powPut s j a2 = (powOf s j).2.put a2 (ofK (powOf s j).1) := rfl

omit [Host] in
/-- `g_note(j)` and `g_pow(j)` keep the segment's ranges. -/
theorem powOf_ranges (s : SegMem GPow) (j : Nat) : SegMem.SameRanges s (powOf s j).2 := (SegMem.gNote_ranges s j).trans (SegMem.gPow_ranges _ j)

omit [Host] in
/-- `g_note(j)` and `g_pow(j)` keep the cache sound. -/
theorem powOf_sound {s : SegMem GPow} (h : CacheSound s) (hg : s.mem.g.Inv) (j : Nat) : CacheSound (powOf s j).2 := (h.gNote hg j).core (SegMem.gPow_core _ j)

/-- **From `put`'s entry to the bumps' entry**: the put copy `P` (its walks' facts given), from a
cut `B` at its entry with `POut`; `BumpsPre` at `powPut`, or a stop entry. -/
theorem pow_tail (hR : E.Ok) (hF : E.Full) (hI : HIn E W.c.toHCtx) (hop : OpPre W.c) (hp : Placed code k) (hO : OverE E W.c.rt W.c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      W.c.rt W.c.S) (hSp : SpreadE E W.c.rt W.c.S) (H : WPre W) {j : Nat} {B : Cut2}
    (hB : OutCut B) {P : PutIx} (hBi : B.i = P.start) {regs : List (Reg64 × Sym)}
    (hreg : regs = [] ∨ (regs = [(.rsi, .var 63)] ∧ B.S.reg .rsi = some (.var 63)))
    {cs : List Nat} {S0 : SState}
    (hw : run code jt cs (putStart P regs).i (putStart P regs).S =
      some [{ conds := [], S := S0, stop := .at (putCuts P).ens.i }])
    (hok : edgeOk2 (σEP S0) (putStart P regs) (putCuts P).ens 2 S0
      ([(0, 200, 224)] ++ [(1, 248, 256)]) = true)
    (hcov : ((putStart P regs).dirty ++ ([(0, 200, 224)] ++ [(1, 248, 256)])).all
      (covered (σEP S0) [] (putStart P regs) (putCuts P).ens) = true)
    (hvals : σEP S0 = [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 63))])
    (hC : (putCuts P).Ok []) (Wk : WalksL (putCuts P) jt 63 (.reg .rdx) (.reg .rcx) (.reg .rax))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH B (POut W j) g st) (hroom : Room E W.s 1 1) :
    Eventually E.tr
      (fun st' ↦ (st'.pc = Host.addrOf (k + 8317) ∧
        BumpsPre W.c W.a2 W.a3 (powPut W.s j W.a2) st'.data) ∨ E.Stp st') st := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, -⟩, h61⟩ := hA.p
  have HF := hframe H
  have hwg := wgh hg
  have hBrs : B.rs = PutKit.rs ++ [(50, 648), (51, 16)] := by rw [hB.rs]; rfl
  have K1 := keeps_powOf W.s j
  have M0 : Mid W.c W.s W.m := H.pre.toMid
  -- `Mid` at `put`'s entry.
  have hrsp : rspOf st.data = W.c.R := PutKit.cut_rsp hBrs hB.rsp hA hg
  have hr15 : reg st.data .r15 = reg W.m .r15 := by
    show st.data.regs.get64 .r15 = _
    rw [hA.m.regs .r15 _ hB.r15]
    exact hA.fixed.regs .r15
  have M1 : Mid W.c (powOf W.s j).2 st.data :=
    M0.of_step H.step H.rows H.on H.frame H.lk H.rowsOff hs
      (fun p hp ↦ wp_mid HF rfl rfl H.pre.entry.1 (by decide) hp)
      (fun p hp ↦ PutKit.WP_ro HF (frIn H) hp) K1.own (powOf_ranges _ j) (powOf_sound M0.cache H.on.held.inv j) K1.rows (K1.nbump.trans M0.nbump)
      (fun k' ↦ by rw [K1.counts k']; exact M0.fit k') hrsp hdf hr15
      (keep_at HF rfl hBrs hA hg hB.dirty)
  obtain ⟨σ', h', tb', hst', hra', hOn', hF', hlk', hro'⟩ := M1.step
  -- The put piece.
  let X := putX W σ' h' tb' st.data j
  have HX : HFrame X.d := ⟨M1.rsp, hOn', M1.align, hF', hlk', ownPaged_of_own M1.ownPaged M1.own⟩
  have ha2 := a2_lt H
  have ha3 := a3_lt H
  have hv32 : W.v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt H.a2W8; simpa using this
  have S : StartAt X W.a3 W.v32 := {
    r13 := by
      show st.data.regs.get64 .r13 = _
      rw [hA.m.regs .r13 _ hB.r13]
      exact h61
    rdi := by
      show st.data.regs.get64 .rdi = _
      rw [hA.m.regs .rdi _ hB.rdi]
      show (B.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [(base_rsW (k := k) hB.rs hg).2.1, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      rfl
    segW := by
      have := frame_wordP (X := px W) (o := 0) hBrs hA hg hB.w0 (x := W.c.sa.toNat) (by
        show ((B.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [(base_rsW (k := k) hB.rs hg).2.1, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]) (by have := W.c.sa.isLt; simpa using this)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    a2W := frame_wordP (X := px W) (o := 32) hBrs hA hg hB.w32 (by
      show (g 63).toNat = _; rw [hwg.v32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]) (by
      simpa using hv32)
    a3W := frame_wordP (X := px W) (o := 24) hBrs hA hg hB.w24 (x := W.a3) (by
      show (NativeRustcX64.Sym.bytesOf (g 56) 0 4).toNat = _
      rw [hwg.a3]
      simp only [NativeRustcX64.Sym.bytesOf, BitVec.toNat_ofNat]
      omega) (by omega)
    a3W48 := frame_wordP (X := px W) (o := 48) hBrs hA hg hB.w48 (x := W.a3) (by
      show (g 56).toNat = _; rw [hwg.a3, BitVec.toNat_ofNat]; omega) (by omega)
    low := H.v32a
    df := hdf
    ex := rfl
    v1 := rfl
    v2 := rfl }
  have HL : LPre X frP [] :=
    { toHFrame := HX, ex := S.exOk, tlt := ha2, frIn := PutKit.frIn_of HX (by decide),
      osOk := by decide }
  have hr : StartRegs X W.v32 regs := by
    rcases hreg with rfl | ⟨rfl, hrsi⟩
    · exact .inl rfl
    · refine .inr ⟨rfl, ?_⟩
      show st.data.regs.get64 .rsi = _
      rw [hA.m.regs .rsi _ hrsi]
      exact hwg.v32
  have hst : st = ⟨X.d.m0, Host.addrOf (k + P.start)⟩ := by
    rw [← hBi, ← hA.pc]
    rfl
  rw [hst]
  have hIX : HIn E X.d := M1.hin hop hI hst' (hroom.same (powOf_uses _ _))
  refine (put_runW hR hF hIX hp hO hG hSp HL S hr hw hok hcov hvals hC Wk).bindR fun st' h ↦ ?_
  rcases h with ⟨g', hE⟩ | h
  · obtain ⟨hg', hdf', σ3, h3, tb3, hs3, -⟩ := hE.p
    obtain ⟨xr, x15, x12, x14, xw32, xw24, xw48, xd⟩ := exit_facts
    have hErs : (putCuts P).exit.rs = PutKit.rs ++ [] := rfl
    have K2 := keeps_put (powOf W.s j).2 W.a2 (ofK (powOf W.s j).1)
    have hrsp' : rspOf st'.data = W.c.R := PutKit.cut_rsp hErs xr hE hg'
    have hr15' : reg st'.data .r15 = reg st.data .r15 := by
      show st'.data.regs.get64 .r15 = _
      rw [hE.m.regs .r15 _ x15]
      exact hE.fixed.regs .r15
    have M2 : Mid W.c (powPut W.s j W.a2) st'.data := by
      rw [powPut_eq]
      exact M1.of_step hst' hra' hOn' hF' hlk' hro' hs3
        (fun p hp ↦ wp_mid HX rfl rfl H.pre.entry.1 (by decide) hp)
        (fun p hp ↦ PutKit.WP_ro HX HL.frIn hp) K2.own (SegMem.put_ranges _ _ _) (M1.cache.core (SegMem.put_core _ _ _)) K2.rows (K2.nbump.trans M1.nbump)
        (fun k' ↦ by rw [K2.counts k']; exact M1.fit k') hrsp' hdf' hr15'
        (keep_at HX rfl hErs hE hg' xd)
    have h63 := S.g63 hg'
    have hw32 := frame_wordP (X := X) (o := 32) hErs hE hg' xw32 (by
      show (g' 63).toNat = _; rw [h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]) (by
      simpa using hv32)
    have hlow : W.v32 % 2 ^ 32 = W.a2 := H.v32a
    have e12 : (reg st'.data .r12).toNat = W.a2 := by
      show (st'.data.regs.get64 .r12).toNat = _
      rw [hE.m.regs .r12 _ x12]
      show (UnOp.apply .trunc .W32 (g' 63)).toNat = _
      rw [h63]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have e14 : (reg st'.data .r14).toNat = W.a2 + 1 := by
      show (st'.data.regs.get64 .r14).toNat = _
      rw [hE.m.regs .r14 _ x14]
      show (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (g' 63)) (BitVec.ofNat 64 1)).toNat = _
      rw [h63]
      simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth,
        BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine .done _ (.inl ⟨hE.pc, {
      toMid := M2
      a2Lt := H.pre.a2Lt
      a3Lt := H.pre.a3Lt
      a2W := by have := wordAt4 hw32; rwa [hlow] at this
      a3W := frame_wordP (X := X) (o := 24) hErs hE hg' xw24 (x := W.a3) (by
        show (g' 56).toNat = _; rw [S.g56 hg', BitVec.toNat_ofNat]; omega) (by omega)
      a3W48 := frame_wordP (X := X) (o := 48) hErs hE hg' xw48 (x := W.a3) (by
        show (g' 56).toNat = _; rw [S.g56 hg', BitVec.toNat_ofNat]; omega) (by omega)
      r12 := e12
      r14 := e14 }⟩)
  · exact .done _ (.inr h)


/-- **`Pc`'s and `Fp`'s write**, from the write's entry: `BumpsPre` at `writeOf`; `Cell` to its
entry (`cellEnt`) with the entry's facts; or a stop entry. -/
theorem ent_write (hR : E.Ok) (hF : E.Full) (hI : HIn E W.c.toHCtx) (hop : OpPre W.c) (hp : Placed code k) (hCi : CacheInsertE E W.c.rt W.c.S)
    (hO : OverE E W.c.rt W.c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      W.c.rt W.c.S) (hSp : SpreadE E W.c.rt W.c.S) (H : WPre W) (hpc2 : W.c.pc + 2 < 2 ^ 32)
    (hroom : Room E W.s 1 1) :
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧
          BumpsPre W.c W.a2 W.a3 (writeOf W.mode W.c.pc W.c.fp W.s W.a2 W.a3) st.data) ∨
        (W.mode = .cell ∧ AtW k W cellEnt (PEnt W) st) ∨ E.Stp st)
      ⟨W.m, Host.addrOf (k + 6503)⟩ := by
  refine (ent_run hR hF (H.pre.toMid.hin hop hI H.step hroom) hp H.pre.toMid.cache hCi H hpc2).bindR fun st h ↦ ?_
  rcases h with ⟨hm, g, hA⟩ | ⟨hm, g, hA⟩ | h | h
  · rw [hm, writeOf_pc]
    exact (pow_tail hR hF hI hop hp hO hG hSp H pcOut_ok (P := pcIx) rfl (regs := []) (.inl rfl) Pc.wS
      Pc.ok_SE.1 Pc.ok_SE.2 Pc.ok_E_vals Pc.cuts_ok Pc.walks hA hroom).monoR
      fun _ h ↦ h.imp_right .inr
  · rw [hm, writeOf_fp]
    exact (pow_tail hR hF hI hop hp hO hG hSp H fpOut_ok.1 (P := fpIx) rfl (regs := [(.rsi, .var 63)])
      (.inr ⟨rfl, fpOut_ok.2⟩) Fp.wS Fp.ok_SE.1 Fp.ok_SE.2 Fp.ok_E_vals Fp.cuts_ok Fp.walks
      hA hroom).monoR fun _ h ↦ h.imp_right .inr
  · exact .done _ (.inr (.inl h))
  · exact .done _ (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
