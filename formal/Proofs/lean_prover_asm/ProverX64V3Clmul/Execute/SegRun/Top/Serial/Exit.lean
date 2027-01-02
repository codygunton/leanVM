module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsOff
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Acc

/-!
# `segments::run`'s serial part (x86-64): its two exits after a walk

From an error in the slot at `R + 1024` (directive 4795, `err_exit`) and from the program's end
(4839, `done_exit`) to the epilogue (4843) with the result in place (`Ret`). Both write only the
result, which the objects and their blocks are apart from.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (LoopsRows)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

public section

/-! ## The error copied -/

/-- **An error copied** with its 104 bytes. -/
theorem errAt_move {d d' : DataMem} {a a' : BitVec 64} {eb : List Region} (h : ErrAt d a eb)
    (hc : ∀ i < 104, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ErrAt d' a' eb := by
  obtain ⟨cap, ptr, tag, cap', ptr', h0, hlt, h8, h24, h5, heb⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ 104 → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a' + BitVec.ofNat 64 o) n v := fun hle hw ↦
    WalkMem.wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have e0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have h0' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [e0]; exact h0)
  rw [e0] at h0'
  refine ⟨cap, ptr, tag, cap', ptr', h0', hlt, cp (o := 8) (n := 8) (by decide) h8,
    cp (o := 24) (n := 4) (by decide) h24, fun ht ↦ ?_, heb⟩
  obtain ⟨h32, h40⟩ := h5 ht
  exact ⟨cp (o := 32) (n := 8) (by decide) h32, cp (o := 40) (n := 8) (by decide) h40⟩

/-- **Which error it is** goes with the copy. -/
theorem errIs_move {d d' : DataMem} {a a' : BitVec 64} {e : ProverAsm.Model.Execute.ExecError}
    (h : ErrIs d a e)
    (hc : ∀ i < 104, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ErrIs d' a' e := by
  have cp : ∀ {o : Nat}, o + 8 ≤ 104 → wordOf d' (a' + BitVec.ofNat 64 o) 8 =
      wordOf d (a + BitVec.ofNat 64 o) 8 := fun {o} ho ↦ by
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hc (o + i) (by omega)]
  unfold ErrIs at h ⊢
  rw [cp (o := 8 * 3) (by decide), cp (o := 8 * 12) (by decide)]
  exact h

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} {σ : RtState}
  {bl eb lv : List Region} {tb : Option GPowHdr} {st : MachineState}

/-! ## A write of the result alone -/

/-- What is apart from the result stays where only the result changed. -/
theorem off_res (hL : Layout c) {d d' : DataMem}
    (hout : ∀ p, ¬ InRange c.res 104 p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat}
    (hap : Apart c.res 104 a n) (hn : NoWrap a n) :
    ∀ p, InRange a n p → d'.get? p = d.get? p := fun p hp ↦
  hout p (not_inRange_of_apart' (Merge.apart_comm hap) hn
    (hL.noWrap (c.res, 104) (by simp [baseRegions])) hp)

/-- **The `Mem` stays** where only the result changed. -/
theorem memFull_off (hL : Layout c) {d d' : DataMem} (hso : Sofar c σ lv tb d)
    (hout : ∀ p, ¬ InRange c.res 104 p → d'.get? p = d.get? p) (hG : GroupOff c lv d)
    {hm : MemHdrs} {y : ProverAsm.Model.Execute.Mem GPow} (hM : MemFullAt d c.ma hm y)
    (hlv : ∀ r ∈ hm.blocks y, r ∈ lv)
    (hap : ProverAsm.Statement.TranscriptTier.Disjoint (hm.blocks y)) :
    MemFullAt d' c.ma hm y := by
  have hma : (c.ma, memBytes) ∈ objRegions c := List.mem_cons_of_mem _ List.mem_cons_self
  have hnm := hL.objs_noWrap _ hma
  have live : ∀ r ∈ hm.blocks y, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (hlv r hr)
  have grp := fun h0 : hm.t.mask = 0 ↦ by
    obtain ⟨w1, w2⟩ := memFull_emptyWords hM h0
    exact hG _ w1 w2
  refine MemFullAt.agree hM ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
      ⟨fun r hr ↦ hso.objsLive _ hma r (live r hr), hap.2⟩⟩
    (fun h0 ↦ ⟨(grp h0).1, (grp h0).2.1⟩)
    (fun h0 q hq ↦ (grp h0).2.2 q (List.mem_cons_of_mem _ ?_)) (fun p hp ↦ ?_)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnm
    · exact hap.1 r hr
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hlv q ((hm.blocks_perm y).mem_iff.mpr
        (List.mem_append_left _ hq)))
  · rcases hp with ⟨r, hr, hin⟩ | ⟨h0, hin⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact off_res hL hout (hL.apart 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide)
          rfl rfl) hnm p hin
      · exact off_res hL hout (hso.objsLive (c.res, walkResBytes) List.mem_cons_self r (live r hr))
          (hap.1 r hr) p hin
    · exact off_res hL hout (Merge.apart_comm ((grp h0).2.2 (c.res, walkResBytes)
        List.mem_cons_self)) (grp h0).1 p hin

omit [Host] in
/-- The frame's word `64` is in its region. -/
theorem word64_in (R : BitVec 64) {i : Nat} (hi : i < 8) :
    InRange (R - 8#64) 2456 (R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := by
  have e : R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i - (R - 8#64) = BitVec.ofNat 64 (72 + i) := by bv_omega
  show (R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i - (R - 8#64)).toNat < 2456
  rw [e, BitVec.toNat_ofNat]
  omega

/-- **A leaf that writes the result alone**, with RSP `R`: `Base` where it goes, no other byte
changed, and the pool's state stays. -/
theorem res_leaf {C : Cut2} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hC : C = sc i regs [] [] [] [] [] [] ret [] [] []) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH C P g st c.rel) (hg : BaseG c it g) (hL : Layout c)
    (hb : Base c i σ lv tb st) {S : SState} {st' : MachineState}
    (hm : Match (C.envAt c.k g st.data) S st'.data) (hw : writesWithin S [(1, 0, 104)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {j : Nat} (hpc : st'.pc = Host.addrOf (c.k + j)) :
    Base c j σ lv tb st' ∧
      (∀ p, ¬ InRange c.res 104 p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      (PoolAt c σ tb lv st.data.dmem → PoolAt c σ tb lv st'.data.dmem) := by
  have hR : C.regions g = baseRegions c := by
    rw [hC]
    exact (hg.regions i regs [] [] [] [] [] [] ret [] [] []).trans (List.append_nil _)
  have h1 : (C.regions g)[1]? = some (c.res, 104) := by rw [hR]; rfl
  have hn : NoWrap c.res 104 := hL.noWrap (c.res, 104) (by simp [baseRegions])
  have hlim : ∀ q ∈ [((1 : Nat), (0 : Nat), (104 : Nat))], LimGood c lv (C.envAt c.k g st.data) q := fun q hq ↦ by
    rw [List.mem_singleton.mp hq]
    exact limGood_base hg hL hb.sofar hC (.inr (.inl ⟨rfl, le_rfl⟩))
  have hout : ∀ p, ¬ InRange c.res 104 p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    refine hm.sameOutside_within hA.wf hw p fun ⟨q, hq, b, sz, hb', h2, h3⟩ ↦ hp ?_
    rw [List.mem_singleton.mp hq] at hb' h2 h3
    cases h1.symm.trans hb'
    exact (ProverX64V3Clmul.Runtime.inRange_iff hn).mpr ⟨h2, h3⟩
  have hb1 : Base c j σ lv tb st' := by
    refine Base.leaf hA hb hm hw hlim hpc ?_
    refine (hm.regs .rsp _ hrsp).trans ?_
    show (C.envAt c.k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [(sc_at hA hC).2, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hfr : ∀ i < 8, st'.data.dmem.get? (c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h0 : (c.R - 8#64, 2456) ∈ baseRegions c := List.mem_cons_self
    exact off_res hL hout (Merge.apart_comm (hL.apart 0 1 (c.R - 8#64, 2456) (c.res, 104) (by decide) (by decide)
      rfl rfl)) (hL.noWrap _ h0) _ (word64_in c.R hi)
  exact ⟨hb1, hout, fun hP ↦ hP.write hL hb.sofar hb1.sofar
    (fun a ⟨q, hq, h'⟩ ↦ (hlim q hq a ⟨q, List.mem_singleton_self _, h'⟩).1) (fun a ⟨q, hq, b, sz, hb', h2, h3⟩ ↦ by
      rw [List.mem_singleton.mp hq] at hb' h2 h3
      cases h1.symm.trans hb'
      exact hL.res_mem ((ProverX64V3Clmul.Runtime.inRange_iff hn).mpr ⟨h2, h3⟩)) (hm.sameOutside_within hA.wf hw)
    (hm.kept_ro hA.wf) (hP.inTask.of_agree hfr)⟩

/-! ## The exits -/

/-- **At the epilogue** (`AtRet`), with `LanesPin.on` and after an error with the steps' `Vec` whole. -/
@[expose] def AtRetPin [LanesPin] (c : Ctx) (st : MachineState) : Prop := AtRet c st ∧ (LanesPin.on → LanesOnErr st.data.dmem c.res c.la)

/-- **An error of a walk** (directive 4795) copied to the result, to the epilogue. -/
theorem err_exit [LanesPin] (hp : PlacedBut 2006 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hb : Base c 4795 σ (bl ++ eb) tb st) (hP : PoolAt c σ tb (bl ++ eb) st.data.dmem) (hs : HeadSlots c it st.data.dmem)
    (hregs : ∀ p ∈ exERegs, st.data.regs.get64 p.1 = p.2.eval (exE.envAt c.k g st.data))
    (hap : ProverAsm.Statement.TranscriptTier.Disjoint (bl ++ eb))
    {e : ProverAsm.Model.Execute.ExecError} (hrun : c.Run' c.x0 (.error e))
    (he : ErrAt st.data.dmem (c.R + 1024#64) eb) (hi : ErrIs st.data.dmem (c.R + 1024#64) e)
    (ht : RunTaken st.data.dmem c.ra) (hG : GroupOff c (bl ++ eb) st.data.dmem) {hm : MemHdrs}
    {y : ProverAsm.Model.Execute.Mem GPow} {hk : VecHdr} {n : Nat}
    (hM : MemFullAt st.data.dmem c.ma hm y) (hV : VecHdrAt st.data.dmem c.la hk n)
    (hLn : LanesPin.on → LanesForm st.data.dmem c.la) (hbl : bl = hm.blocks y ++ hk.block lanesBytes) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRetPin c st') st := by
  have hR : exE.regions g = baseRegions c :=
    (hg.regions 4795 exERegs [] [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH exE (fun _ _ ↦ True) g st c.rel :=
    at2_of_base hb hL hg hs (C := exE) (regs := exERegs) (words := []) (rs := []) (al := [])
      (ro := []) (born := []) (vregs := []) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl
      (fun _ h ↦ absurd h List.not_mem_nil) hregs
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
      (fun r b n hr h ↦ by
        rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h) trivial
  obtain ⟨hcp, hw, hsp⟩ := exE_leaf
  refine At2.walkB hp hA wExE ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hb1, hout, hpool⟩ := res_leaf (C := exE) rfl hA hg hL hb hm1 hw hsp hpc
  have h0 : (exE.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have h1 : (exE.regions g)[1]? = some (c.res, 104) := by rw [hR]; rfl
  have hE0 : (exE.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := exE) rfl).2
  have hcopy : ∀ i < 104, st1.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.R + 1024#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h := WalkMem.Match.copy_bytes' hm1 hcp (b := c.res) (sz := 104) h1 (by decide)
      (fun i hi ↦ by
        rw [hE0]
        exact hA.wf.mapped 0 _ _ h0 (1032 + i) (by omega)) i hi
    rw [Nat.zero_add, hE0] at h
    refine h.trans (congrArg (fun a ↦ st.data.dmem.get? a) ?_)
    rw [show 1032 + i = (1024 + i) + 8 by omega, Merge.frame_add, BitVec.ofNat_add,
      ← BitVec.add_assoc]
  have hd := (LoopEntry.disjoint_append_iff.mp hap).1
  rw [hbl] at hd
  have hra : ∀ p, InRange c.ra 288 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 4 (c.res, 104) (c.ra, 288) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.ra, 288) (by simp [baseRegions]))
  have hla : ∀ p, InRange c.la 24 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 5 (c.res, 104) (c.la, 24) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.la, 24) (by simp [baseRegions]))
  exact .done _ ⟨⟨σ, bl, eb, tb, ⟨hb1, hap, .error e, hrun, errAt_move he hcopy, errIs_move hi hcopy,
    runTaken_of_agree ht hra, hm, y, hk, n,
    memFull_off hL hb.sofar hout hG hM
      (fun r hr ↦ List.mem_append_left _ (hbl ▸ List.mem_append_left _ hr))
      (LoopEntry.disjoint_append_iff.mp hd).1,
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hV hla, hbl⟩, hpool hP⟩, fun h _ ↦ (hLn h).of_agree hla⟩

/-- **The program's end** (directive 4839): `Ok(true)` in the result, to the epilogue. -/
theorem done_exit [LanesPin] (hp : PlacedBut 2006 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hb : Base c 4839 σ bl tb st) (hP : PoolAt c σ tb bl st.data.dmem) (hs : HeadSlots c it st.data.dmem) {y : WalkState GPow}
    {rows : List ProverAsm.Model.Trace.CountRow}
    (hpre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y
      (c.es0 ++ rows.map (·.emit)) bl tb (c.virt st.data.dmem))
    (hrun : c.Run' c.x0 (.ok (some y))) (hrows : LoopsRows c.plan c.prog c.threads c.x0 y rows) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRetPin c st') st := by
  have hR : exD.regions g = baseRegions c :=
    (hg.regions 4839 [] [] [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH exD (fun _ _ ↦ True) g st c.rel :=
    at2_of_base hb hL hg hs (C := exD) (regs := []) (words := []) (rs := []) (al := [])
      (ro := []) (born := []) (vregs := []) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
      (fun r b n hr h ↦ by
        rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h) trivial
  obtain ⟨hws, hw, hsp⟩ := exD_leaf
  refine At2.walkB hp hA wExD ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hb1, hout, hpool⟩ := res_leaf (C := exD) rfl hA hg hL hb hm1 hw hsp hpc
  have h1 : (exD.envAt c.k g st.data).regions[1]? = some (c.res, 104) := by
    show (exD.regions g)[1]? = _
    rw [hR]; rfl
  have w0 := Ends.Match.word_written hm1 hws List.mem_cons_self h1 (by decide)
  have w8 := Ends.Match.word_written hm1 hws (List.mem_cons_of_mem _ List.mem_cons_self) h1
    (by decide)
  rw [show c.res + BitVec.ofNat 64 0 = c.res from BitVec.add_zero _,
    show ((Sym.lit 18446744073709551615).eval (exD.envAt c.k g st.data)).toNat % 256 ^ 8 =
      2 ^ 64 - 1 from rfl] at w0
  rw [show ((Sym.lit 1).eval (exD.envAt c.k g st.data)).toNat % 256 ^ 1 = 1 from rfl] at w8
  have hma : ∀ p, InRange c.ma 768 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.ma, 768) (by simp [baseRegions]))
  have hra : ∀ p, InRange c.ra 288 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 4 (c.res, 104) (c.ra, 288) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.ra, 288) (by simp [baseRegions]))
  have hla : ∀ p, InRange c.la 24 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 5 (c.res, 104) (c.la, 24) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.la, 24) (by simp [baseRegions]))
  have hdisj := hpre.disj
  have hbn : ∀ r ∈ bl, NoWrap r.1 r.2 := fun r hr ↦ hdisj.1 r (List.mem_append_right _ hr)
  have hbs : ∀ p, InRegions bl p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p ⟨r, hr, hin⟩ ↦ off_res hL hout (hb.sofar.objsLive (c.res, walkResBytes)
      List.mem_cons_self r (hb.sofar.live_of_lv hr)) (hbn r hr) p hin
  have objs : WalkMem.ObjsAt c.K st1.data.dmem c.ma c.ra c.la y
      (c.es0 ++ rows.map (·.emit)) bl := by
    refine objsAt_agree hpre.objs ⟨fun r hr ↦ hdisj.1 r ?_, hdisj.2.sublist ?_⟩
      (fun ctrl h2 h3 ↦ ?_) hma hra hla hbs fun q hq ↦ hout q fun hin ↦
        (reads_static hpre hq).2.2.1 ⟨(c.res, walkResBytes),
          List.mem_append_left _ List.mem_cons_self, hin⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
    · obtain ⟨a1, a2, -, -, a5⟩ := hpre.empty.1 ctrl h2 h3
      refine ⟨a1, a2, fun r hr ↦ a5 r ?_, off_res hL hout (Merge.apart_comm (a5
        (c.res, walkResBytes) (List.mem_append_left _ List.mem_cons_self))) a1⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
  have len : WordAt st1.data.dmem (c.ra + 40#64) 8 c.plan.prog.size :=
    WordAt.of_agree hpre.countsLen fun i hi ↦ hra _
      (ProverX64V3Clmul.Hints.inRange_off (o := 40) (by show 40 + i < 288; omega))
  refine .done _ ⟨⟨σ, bl, [], tb, ⟨by rw [List.append_nil]; exact hb1, ?_, .ok (some y), hrun, rfl,
    ⟨rows, hrows, objs⟩, w0, w8, len⟩, by rw [List.append_nil]; exact hpool hP⟩, fun _ ↦ .of_ok w0⟩
  rw [List.append_nil]
  exact ⟨hbn, hdisj.2.sublist (List.sublist_append_right _ _)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
