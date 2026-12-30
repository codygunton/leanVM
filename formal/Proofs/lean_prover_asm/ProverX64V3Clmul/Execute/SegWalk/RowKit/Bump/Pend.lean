module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Own

/-!
# An opcode handler's row piece (x86-64): `bump(c)` on another cell

From the overlay cell `over` returned:

- `over_pend`, `over_grow`: its count raised (`count_over`), to the pending count's room, through
  `grow_one<(u8, u32)>` when the pending counts are full;
- `pend_store`: the pending counts' pointer, the count's slot;
- `pend_tag`: the pending count pushed, `nbump` raised, `bump(c)` done (`sB_other`); ghost 40 the
  pending counts' new length.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open Bump

public section

variable [Host] {k : Nat} {r : RC} {c : Nat}

namespace RC

/-- The overlay cell's count below `2^32` after one more. -/
theorem x0_fit (B : r.BLoc c) (hown : r.s.own c = false) : (x0 r.s c).count + 1 < 2 ^ 32 := by
  have := B.fit
  rw [show r.s.slot c = r.s.over c by simp [SegMem.slot, hown]] at this
  rw [x0, over_ensure_fst _ hown]
  exact this

/-- **The overlay cell's count**, as ghost 90 reads it at the overlay cell's cut. -/
theorem over_cnt {D : List (Nat × Nat × Nat)} {io : Nat} {regs : List (Reg64 × Sym)}
    {ws : List Write} {ret : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st) :
    (Sym.load 3 24 4).eval ((overOf D io regs ws ret).envAt k g st.data) =
      BitVec.ofNat 64 (r.s.slot c).1.count := by
  obtain ⟨hg, -, -, hown, -, hcell⟩ := hA.p
  have hreg := regions_gh (k := k) (B := overOf D io regs ws ret) (more := [(23, 32)]) rfl hg
    (d := st.data)
  rw [Arith.Reads.load_of (Env.base_eq (by rw [hreg]; rfl)) hcell.count,
    show r.s.slot c = r.s.over c by simp [SegMem.slot, hown], x0, over_ensure_fst _ hown]

variable {D : List (Nat × Nat × Nat)} {io : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
  {ret : Nat}

/-- **The overlay cell's count raised** at a leaf from the overlay cell's cut writing its count
(region 3's `24`) and the frame: the machine on its segment as `sC`, in the tables with the
bucket's cell. -/
theorem count_over (B : r.BLoc c) {g : Nat → BitVec 64} {st : MachineState} {σc : RtState}
    {hc : SegHdrs} {tbc : Option GPowHdr} (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st)
    (hS : r.Seg σc hc (sO r.s c) tbc st.data) {i : Nat} (hi : i ≤ hc.x.over.mask)
    (hf : (hc.x.over.ctrl i).toNat < 0x80) (hkey : hc.x.over.key i = c)
    (h23 : g 23 = bucketAt hc.x.overCtrl i + 8#64) (hown : r.s.own c = false)
    {S : SState} {d1 : MachineData} (hm : Match ((overOf D io regs ws ret).envAt k g st.data) S d1)
    {lim : List (Nat × Nat × Nat)} (hwl : writesWithin S lim = true)
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ q = (3, 24, 28))
    {vc : Sym} (hw : ∀ i' < 4, findWrite 3 (24 + i') S.mem = some (vc, i')) (hvc : CntOk vc) :
    SegHeld σc d1.dmem r.c.sa (hc.setOver i { x0 r.s c with count := (x0 r.s c).count + 1 })
      (sC r.s c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  have P := B.pre
  obtain ⟨hg, -, -, -, -, hcell⟩ := hA.p
  have hrs : (overOf D io regs ws ret).rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h0 : ((overOf D io regs ws ret).envAt k g st.data).regions[0]? =
      some (r.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h3 : ((overOf D io regs ws ret).envAt k g st.data).regions[3]? = some (g 23, 32) := by
    rw [hreg]; rfl
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hfit := x0_fit B hown
  have hload : (Sym.load 3 24 4).eval ((overOf D io regs ws ret).envAt k g st.data) =
      BitVec.ofNat 64 (x0 r.s c).count :=
    Arith.Reads.load_of (Env.base_eq h3) hcell.count
  have hcnt : WordAt d1.dmem (g 23 + BitVec.ofNat 64 24) 4 ((x0 r.s c).count + 1) :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 24) (n := 4) (by decide) (v := vc) hw
      (hvc _ _ hload hfit) (by show (x0 r.s c).count + 1 < 256 ^ 4; omega) (by decide)
  have hso := hm.sameOutside_within hA.wf hwl
  have hk := hm.kept_ro hA.wf
  have hown0 : (sO r.s c).own c = false := by
    rw [sO]; unfold SegMem.own; rw [over_segOwn]; exact hown
  have e32 : bucketAt hc.x.overCtrl i + 32#64 = g 23 + BitVec.ofNat 64 24 := by
    rw [h23, BitVec.add_assoc]; rfl
  refine H.countOver hk hown0 hi hf hkey (by rw [← h23]; exact hcell) (fun p hp hn ↦ hso p
    fun hin ↦ ?_) (by rw [e32]; exact hcnt)
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hin
  rcases hlim q hq with ⟨e0, hle⟩ | rfl
  · rw [e0, h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact foot_not_frame H hF hp ((inRange_toNat hF.noWrap).2 ⟨by
      show (r.c.R - 8#64).toNat ≤ p.toNat; omega, by
      show p.toNat < (r.c.R - 8#64).toNat + 2808; omega⟩)
  · rw [h3] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hnw3 : NoWrap (g 23) 32 := hA.wf.noWrap 3 _ _ h3
    obtain ⟨hn24, e24⟩ := nw_sub (o := 24) (len := 4) hnw3 (by decide) (by decide)
    exact hn (by rw [e32, inRange_toNat hn24, e24]; dsimp only at hlo hhi; omega)

/-- The overlay cell's cut's facts, unpacked. -/
theorem over_facts {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st) :
    ∃ σc hc tbc i, r.Seg σc hc (sO r.s c) tbc st.data ∧ i ≤ hc.x.over.mask ∧
      (hc.x.over.ctrl i).toNat < 0x80 ∧ hc.x.over.key i = c ∧
      g 23 = bucketAt hc.x.overCtrl i + 8#64 := by
  obtain ⟨-, -, -, -, ⟨σc, hc, tbc, hS, i, hi, hf, hkey, h23⟩, -⟩ := hA.p
  exact ⟨σc, hc, tbc, i, hS, hi, hf, hkey, h23⟩

/-- The overlay cell's bytes are the segment's blocks'. -/
theorem over_segW {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} {d : MachineData}
    (hS : r.Seg σc hc (sO r.s c) tbc d) {i : Nat} (hi : i ≤ hc.x.over.mask)
    (hf : (hc.x.over.ctrl i).toNat < 0x80) {a : BitVec 64}
    (ha : InRange (bucketAt hc.x.overCtrl i + 8#64) 32 a) {g' : ProverAsm.Model.Segments.Segment} :
    SegW r.c.sa hc g' r.c.pg r.c.n a := by
  obtain ⟨blk, hblk, o, ho, hb8⟩ := over_cell_in hS.step.held hi hf
  have hnwB : NoWrap blk.1 blk.2 := hS.step.held.disj.1 _ (mem_segRegions hblk)
  rw [hb8] at ha
  exact .inr (.inl ⟨blk, hblk, inRange_of_off hnwB ho ha⟩)

/-- The pending counts' length and `nbump` at the overlay cell's cut, as the stages'. -/
theorem over_loads {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st)
    {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} (hS : r.Seg σc hc (sO r.s c) tbc st.data) :
    (Sym.load 1 64 8).eval ((overOf D io regs ws ret).envAt k g st.data) =
        BitVec.ofNat 64 (sC r.s c).seg.pending.size ∧
      (Sym.load 1 265 1).eval ((overOf D io regs ws ret).envAt k g st.data) =
        BitVec.ofNat 64 (sC r.s c).seg.nbump ∧
      (Sym.load 1 48 8).eval ((overOf D io regs ws ret).envAt k g st.data) =
        BitVec.ofNat 64 hc.x.pending.cap.toNat ∧
      (sC r.s c).seg.pending.size ≤ hc.x.pending.cap.toNat := by
  have L : SegLoads ((overOf D io regs ws ret).envAt k g st.data) hc (sO r.s c) r.c.pgt r.c.n :=
    loads (more := [(23, 32)]) rfl hA.p.1 hS.step.held
  obtain ⟨h1, h2, -⟩ := over_seg_pending (r.s.ensure c) c
  obtain ⟨c1, c2, -⟩ := sC_pending r.s c
  have e1 : (sC r.s c).seg.pending = (sO r.s c).seg.pending := c1.trans (by rw [sO, h1]; rfl)
  have e2 : (sC r.s c).seg.nbump = (sO r.s c).seg.nbump := c2.trans (by rw [sO, h2]; rfl)
  rw [e1, e2]
  exact ⟨L.plen, L.nbump, L.pcap, L.lt.2.2.2.2.2.2.2.2⟩

variable {ip : Nat} {regsp : List (Reg64 × Sym)} {wsp : List Write}

/-- **The overlay cell's cut to the pending count's room**, the pending counts not full: the
overlay cell's count raised, spilled to the frame's `o` (`32(%rsp)` by default). -/
theorem over_pend (B : r.BLoc c) {o : Nat} {fl : List (Nat × Nat × Nat)}
    (hrspA : (overOf D io regs ws ret).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st) {S : SState}
    (hm : Match ((overOf D io regs ws ret).envAt k g st.data) S st'.data)
    (hc : CondsOk ((overOf D io regs ws ret).envAt k g st.data)
      [((SBool.cmp .eq .W64 (.load 1 64 8) (.load 1 48 8)).not, true)])
    (hpc : st'.pc = Host.addrOf (k + ip))
    (hok : EdgeChk σPend (overOf D io regs ws ret) (pendOf D ip regsp wsp) 3 S (limOverAt o fl) =
      true)
    {vc : Sym} (hw : ∀ i' < 4, findWrite 3 (24 + i') S.mem = some (vc, i'))
    (ho : o + 8 ≤ 1160 := by decide)
    (hfl : FrameLim fl := by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.FrameLim.nil)
    (hvc : CntOk vc :=
      by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.cntS_ok) :
    r.At k (pendOf D ip regsp wsp) (r.qPend c)
      (gOf σPend ((overOf D io regs ws ret).envAt k g st.data)) st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  obtain ⟨hg, -, h30, hown, -, -⟩ := hA.p
  obtain ⟨σc, hc', tbc, i, hS, hi, hf, hkey, h23⟩ := over_facts hA
  have hrs : (overOf D io regs ws ret).rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h3 : ((overOf D io regs ws ret).envAt k g st.data).regions[3]? = some (g 23, 32) := by
    rw [hreg]; rfl
  have H1 := count_over B hA hS hi hf hkey h23 hown hm (FrameAddress.edgeOk2_lim hok)
    (limOverAt_cls ho hfl) hw hvc
  obtain ⟨eo, eg⟩ := sC_own_g r.s c
  have hSeg : r.Seg σc (hc'.setOver i { x0 r.s c with count := (x0 r.s c).count + 1 })
      (sC r.s c) tbc st'.data :=
    leaf_seg (sc' := sC r.s c) P hrs hrspA hA hS hm hok (limOk_overAt ho hfl)
      (fun a ha ↦ by
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
        have hq' : q = (3, 24, 28) := by
          obtain ⟨hq, h3⟩ := List.mem_filter.1 hq
          exact limOverAt_high hfl hq (by simpa using h3)
        subst hq'
        rw [h3] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hnw3 : NoWrap (g 23) 32 := hA.wf.noWrap 3 _ _ h3
        refine over_segW hS hi hf (by
          rw [← h23, inRange_toNat hnw3]; dsimp only at hlo hhi; omega))
      eo eg H1
  obtain ⟨l1, l2, l3, lle⟩ := over_loads hA hS
  have hcond := hc.1
  simp only [SBool.eval] at hcond
  rw [l1, l3, eq64 (by omega) (by have := hc'.x.pending.cap.isLt; omega)] at hcond
  refine next (B := pendOf D ip regsp wsp) (Q' := r.qPend c) hA hm hpc hok hcov hhi (by decide)
    (fresh2_none (by simp [pendOf, mkCut, rs0]))
    (fun q hq ↦ by simp [pendOf, mkCut] at hq) (by rfl)
    ⟨(Arith.Reads.RC.gOf_keep (by decide)).trans h30, ⟨hown, over_cnt hA⟩,
      ⟨σc, _, tbc, hSeg, by simp at hcond; show _ < hc'.x.pending.cap.toNat; omega⟩, l1, l2⟩

/-- **The overlay cell's cut to the pending count's room**, the pending counts full: the overlay
cell's count raised (spilled to the frame's `o`), then `grow_one<(u8, u32)>`, or a stop entry in
it. `hc`: the leaf's test (length = capacity). -/
theorem over_grow {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (B : r.BLoc c) {o : Nat} {fl : List (Nat × Nat × Nat)}
    (hG : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (hrspA : (overOf D io regs ws ret).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k (overOf D io regs ws ret) (r.qOver c) g st) {S : SState}
    (hm : Match ((overOf D io regs ws ret).envAt k g st.data) S st1.data)
    (hc : CondsOk ((overOf D io regs ws ret).envAt k g st.data) [((SBool.cmp .eq .W64 (.load 1 64 8) (.load 1 48 8)).not, false)])
    (hpc : Stop.Ok ((overOf D io regs ws ret).envAt k g st.data) k st1
      (.call Arith.Reads.RC.pendGrowLabel ip))
    (hcall : callOk2 σPend [] [] (overOf D io regs ws ret) (pendOf D ip regsp wsp) 3 S
      ((0, 0, 8) :: limOverAt o fl) climOverGrow [] = true)
    (hwl : writesWithin S ((0, 0, 8) :: limOverAt o fl) = true)
    (hcov : (low ((overOf D io regs ws ret).dirty ++ (0, 0, 8) :: limOverAt o fl ++
      climOverGrow)).all
      (covered σPend [] (overOf D io regs ws ret) (pendOf D ip regsp wsp)) = true)
    (hhb : highBorn (overOf D io regs ws ret)
      ((overOf D io regs ws ret).dirty ++ (0, 0, 8) :: limOverAt o fl ++ climOverGrow) = true)
    (hrdi : S.reg .rdi = some (.ptr 1 48)) (hrsp1 : S.reg .rsp = some (.ptr 0 0))
    {vc : Sym} (hw : ∀ i' < 4, findWrite 3 (24 + i') S.mem = some (vc, i'))
    (ho : o + 8 ≤ 1160 := by decide)
    (hfl : FrameLim fl := by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.FrameLim.nil)
    (hvc : CntOk vc :=
      by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.cntS_ok) :
    Eventually E.tr (fun st2 ↦
      r.At k (pendOf D ip regsp wsp) (r.qPend c)
        (gC σPend [] [] ((overOf D io regs ws ret).envAt k g st.data) st2.data) st2 ∨
        E.Stp st2) st1 := by
  have P := B.pre
  obtain ⟨hg, -, h30, hown, -, -⟩ := hA.p
  obtain ⟨σc, hc', tbc, i, hS, hi, hf, hkey, h23⟩ := over_facts hA
  have hrs : (overOf D io regs ws ret).rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h1 : ((overOf D io regs ws ret).envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
    rw [hreg]; rfl
  have h3 : ((overOf D io regs ws ret).envAt k g st.data).regions[3]? = some (g 23, 32) := by
    rw [hreg]; rfl
  have H1 := count_over B hA hS hi hf hkey h23 hown hm hwl (limOverAt_cls0 ho hfl) hw hvc
  obtain ⟨eo, eg⟩ := sC_own_g r.s c
  obtain ⟨l1, l2, l3, lle⟩ := over_loads hA hS
  have hfull : hc'.x.pending.cap.toNat = r.s.seg.pending.size := by
    have hcond := hc.1
    simp only [SBool.eval] at hcond
    rw [l1, l3, eq64 (by omega) (by have := hc'.x.pending.cap.isLt; omega)] at hcond
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hcond
    rw [← hcond, (sC_pending r.s c).1]
  have hfit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits 8 hc'.x.pending := hI.room.imp_right fun h ↦
    h.counts_growFits (by decide) (show _ ≤ r.s.seg.fixups.size + r.s.seg.pending.size + 1 by rw [hfull]; omega)
  have hnw3 : NoWrap (g 23) 32 := hA.wf.noWrap 3 _ _ h3
  have hnwS : NoWrap r.c.sa 272 := hS.step.held.disj.1 _ List.mem_cons_self
  have hrdi1 : reg st1.data .rdi = r.c.sa + BitVec.ofNat 64 SegVec.pending.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show ((overOf D io regs ws ret).envAt k g st.data).base 1 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq h1]
    rfl
  refine callSeg hF hI (sc1 := sC r.s c) (sc' := sC r.s c) (ret := fun _ h' _ ↦ GrownVec .pending
      (hc'.setOver i { x0 r.s c with count := (x0 r.s c).count + 1 }) (sC r.s c).seg h')
    P hrs hrspA hA hS hm hpc rfl hcall hrsp1 (limOk_overAt0 ho hfl)
    (fun a ha ↦ by
      obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
      have hq' : q = (3, 24, 28) := by
        obtain ⟨hq, h3⟩ := List.mem_filter.1 hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp at h3
        · exact limOverAt_high hfl hq (by simpa using h3)
      subst hq'
      rw [h3] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact over_segW hS hi hf (by rw [← h23, inRange_toNat hnw3]; dsimp only at hlo hhi; omega))
    eo eg H1 rfl (fun _ h ↦ h)
    (fun m hm' ↦ growVec_seg .pending hG σc r.c.sa _ (sC r.s c) r.c.pg r.c.pgt r.c.ga r.c.n
      r.c.gh tbc m hm') (fun h hr ↦ ⟨⟨h, hrdi1⟩, hI.growIn hnwS hr .pending hrdi1 h.toSegOn (eg.trans hS.step.g) hfit⟩) rfl
    (fun a ha ↦ ⟨(1, 0, 272), by simp [climOverGrow], r.c.sa, 272, h1,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega⟩)
    (fun j hj b n hb i' hi' ↦ ?_) hcov hhb (by decide) rfl ?_
  · rw [hreg] at hb
    have hj3 : j = 3 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp at this; omega
    subst hj3
    simp only [List.getElem?_cons_succ, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨(3, 0, 32), by simp [climOverGrow], g 23, 32, h3, ?_, ?_⟩ <;>
      · have := (nw_sub (o := i') (len := 1) hnw3 (by omega) (by decide)).2
        dsimp only; omega
  · intro st2 σ' h' tb' hS2 hret hdf2
    obtain ⟨y, rfl, -, hlt⟩ := hret
    refine ⟨fresh2_none (by simp [pendOf, mkCut, rs0]), fun q hq ↦ by simp [pendOf, mkCut] at hq,
      (gC_keep (by decide) (by decide)).trans h30, ⟨hown, over_cnt hA⟩, ⟨σ', _, tb', hS2, ?_⟩, l1, l2⟩
    exact hlt

/-- **The pending count's room to its store**: the pending counts' pointer, the count's slot. -/
theorem pend_store (B : r.BLoc c) (hrspA : (pendOf D ip regsp wsp).S.reg .rsp = some (.ptr 0 8))
    {is : Nat} {regss : List (Reg64 × Sym)} {wss : List Write}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (pendOf D ip regsp wsp) (r.qPend c) g st) {S : SState}
    (hm : Match ((pendOf D ip regsp wsp).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + is))
    (hok : EdgeChk σPendS (pendOf D ip regsp wsp) (pendSOf D is regss wss) 3 S [] = true) :
    r.At k (pendSOf D is regss wss) (r.qPendS c)
      (gOf σPendS ((pendOf D ip regsp wsp).envAt k g st.data)) st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  set A := pendOf D ip regsp wsp with hAdef
  obtain ⟨hg, -, h30, ⟨hown, h90⟩, ⟨σc, hc, tbc, hS, hlt⟩, h36, h37⟩ := hA.p
  have hrs : A.rs = rs0 ++ [] := rfl
  obtain ⟨hSeg, -⟩ := leaf_seg0 P hrs hrspA hA hS hm hok
  have L : SegLoads (A.envAt k g st.data) hc (sC r.s c) r.c.pgt r.c.n := loads hrs hg hS.step.held
  set g' := gOf σPendS (A.envAt k g st.data) with hg'
  have h39 : g' 39 = hc.x.pending.ptr := by
    show (Sym.load 1 56 8).eval _ = _
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h36' : (A.envAt k g st.data).vars 36 = BitVec.ofNat 64 (sC r.s c).seg.pending.size := h36
  have h24 : g' 24 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * (sC r.s c).seg.pending.size) := by
    show (mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin]
    show (Sym.load 1 56 8).eval _ + BinOp.apply .mul .W64 ((A.envAt k g st.data).vars 36) _ = _
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq, h36']
    exact congrArg _ (mul8_ofNat _)
  have hg2 : r.Gh g' := gh_of (k := k) (A := A) (d := st.data) (by decide) hg
  refine next (B := pendSOf D is regss wss) (Q' := r.qPendS c) hA hm hpc hok hcov hhi (by decide)
    (fresh2_blockCell (more := []) (len := 8) P hSeg (by decide) (by rfl) (by show 2 ∈ [2]; decide)
      (by show 3 + 0 ∈ [3]; decide) hg2
      (fun q hq ↦ by cases hq) (pend_block hlt) (o := 8 * (sC r.s c).seg.pending.size)
      (by dsimp only; omega) h24) ?_ (by rfl)
    ⟨(Arith.Reads.RC.gOf_keep (by decide)).trans h30,
      ⟨hown, (Arith.Reads.RC.gOf_keep (by decide)).trans h90⟩, ⟨σc, hc, tbc, hSeg, hlt, h39⟩,
      (Arith.Reads.RC.gOf_keep (by decide)).trans h36,
      (Arith.Reads.RC.gOf_keep (by decide)).trans h37⟩
  intro q hq
  simp only [pendSOf, mkCut, List.mem_singleton] at hq
  subst hq
  have hreg := regions_gh (k := k) (B := pendSOf D is regss wss) (more := [(24, 8)]) rfl hg2
    (d := st'.data)
  show (mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ =
    ((pendSOf D is regss wss).envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
  rw [eval_mkAdd64, eval_mkBin, Env.base_eq (by rw [hreg]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show g' 39 + BinOp.apply .mul .W64 (g' 36) _ = g' 24
  rw [h39, h24, show g' 36 = g 36 from rfl, h36]
  exact congrArg _ (mul8_ofNat _)

/-- **The pending count's store to `bump(c)`'s end**: the pending count pushed, `nbump` raised,
`bump(c)` done (`sB_other`); ghost 40 the pending counts' new length. The count's cell is the
low 32 bits of `x` (`trunc32 x` stored); `nbump`'s byte any `nb` of its value. -/
theorem pend_tag_b (B : r.BLoc c) {is it : Nat} {regss regt : List (Reg64 × Sym)}
    {wss wst : List Write}
    (hrspA : (pendSOf D is regss wss).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (pendSOf D is regss wss) (r.qPendS c) g st) {S : SState}
    (hm : Match ((pendSOf D is regss wss).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + it))
    (hok : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] (pendSOf D is regss wss)
      (tagOf D it regt wst) 3 S limPendS = true)
    (hwl : ∀ i < 8, findWrite 1 (64 + i) S.mem = some (.bin .add .W64 (.var 36) (.lit 1), i))
    {nb : Sym} (hwb : ∀ i < 1, findWrite 3 (0 + i) S.mem = some (nb, i))
    (hnbE : ∀ b, (Sym.var 37).eval ((pendSOf D is regss wss).envAt k g st.data) =
      BitVec.ofNat 64 b → b < 2 ^ 8 → nb.eval ((pendSOf D is regss wss).envAt k g st.data) =
        BitVec.ofNat 64 b)
    {x : Sym} (hwc : ∀ i < 4, findWrite 3 (4 + i) S.mem = some (.un .trunc .W32 x, i))
    (hx : Sym.low .W32 (x.eval ((pendSOf D is regss wss).envAt k g st.data)) = BitVec.ofNat 32 c)
    (hwn : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (nbumpW.v, i)) :
    r.At k (tagOf D it regt wst) (r.qTag c)
      (gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] ((pendSOf D is regss wss).envAt k g st.data))
      st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  set A := pendSOf D is regss wss with hAdef
  obtain ⟨hg, -, -, ⟨hown, h90⟩, ⟨σc, hc, tbc, hS, hlt, h39⟩, h36, h37⟩ := hA.p
  have hrs : A.rs = rs0 ++ [(24, 8)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have h3 : (A.envAt k g st.data).regions[3]? = some (g 24, 8) := by rw [hreg]; rfl
  have H := hS.step.held
  have L : SegLoads (A.envAt k g st.data) hc (sC r.s c) r.c.pgt r.c.n := loads hrs hg H
  have hnb : (sC r.s c).seg.nbump + 1 < 2 ^ 8 := by rw [(sC_pending r.s c).2.1]; exact B.nbump
  have hacl := B.c_lt
  -- The count's slot: the pending counts' `ptr + 8 len`.
  have h24 : g 24 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * (sC r.s c).seg.pending.size) := by
    have hal := hA.m.aliases pendSlotS 3 0
      (show List.lookup pendSlotS [(pendSlotS, 3, 0)] = some (3, 0) by simp)
    rw [Env.base_eq h3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show (mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin]
    show g 39 + BinOp.apply .mul .W64 (g 36) _ = _
    rw [h39, h36]
    exact congrArg _ (mul8_ofNat _)
  have hblk := pend_block hlt
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := (sC r.s c).mem.g) hblk
  have hnwB : NoWrap hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) := H.disj.1 _ hmb
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hnw3 : NoWrap (g 24) 8 := hA.wf.noWrap 3 _ _ h3
  -- The words the leaf writes.
  have wLen : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 64) 8
      ((sC r.s c).seg.pending.size + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 64) (n := 8) (by decide) hwl
      (len1_eval h36) (by have := hc.x.pending.cap.isLt; show _ < 256 ^ 8; omega) (by decide)
  have wNb : WordAt st'.data.dmem (g 24 + BitVec.ofNat 64 0) 1 (sC r.s c).seg.nbump :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 0) (n := 1) (by decide) hwb
      (hnbE _ h37 (by omega)) (by show _ < 256 ^ 1; omega) (by decide)
  have wCell : WordAt st'.data.dmem (g 24 + BitVec.ofNat 64 4) 4 c :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 4) (n := 4) (by decide) hwc
      (trunc_eval_of hx hacl) (by show c < 256 ^ 4; omega) (by decide)
  have wNb2 : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 265) 1 ((sC r.s c).seg.nbump + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := nbumpW.v)
      hwn (nbumpS_eval L.nbump hnb) (by show _ < 256 ^ 1; omega) (by decide)
  have hso := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hk := hm.kept_ro hA.wf
  -- `nbump`'s byte is no byte of the count's slot nor of the length's word.
  have hnbN : ∀ p, InRange (g 24) 8 p → ¬ InRange (r.c.sa + 265#64) 1 p := fun p h1' h2' ↦ by
    have hslot : InRange hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) p := by
      rw [h24] at h1'; exact inRange_of_off hnwB (by omega) h1'
    exact not_inRange_of_apart' hnwS hnwB
      ((List.pairwise_cons.1 H.disj.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ hblk)))))
      (inRange_of_off (o := 265) (k := 1) hnwS (by decide) h2') hslot
  have hlenN : ∀ p, InRange (r.c.sa + 64#64) 8 p → ¬ InRange (r.c.sa + 265#64) 1 p :=
    fun p h1' h2' ↦ by
      obtain ⟨n1, e1⟩ := nw_sub (o := 64) (len := 8) hnwS (by decide) (by decide)
      obtain ⟨n2, e2⟩ := nw_sub (o := 265) (len := 1) hnwS (by decide) (by decide)
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, inRange_toNat n1, e1] at h1'
      rw [show (265#64 : BitVec 64) = BitVec.ofNat 64 265 from rfl, inRange_toNat n2, e2] at h2'
      omega
  obtain ⟨hk1, hk2⟩ := patch_kept (a := r.c.sa + 265#64) (n := 1) hk
  have H1 := H.pendPush (c := c) hk1 hlt
    (fun p hf hn1 hn2 ↦ by
      by_cases hin : InRange (r.c.sa + 265#64) 1 p
      · exact patch_in hin
      · rw [patch_out hin]
        refine hso p fun hl ↦ ?_
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hl
        simp only [limPendS, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> dsimp only at hlo hhi
        · rw [h1] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          obtain ⟨n1, e1⟩ := nw_sub (o := 64) (len := 8) hnwS (by decide) (by decide)
          exact hn1 (by rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
            inRange_toNat n1, e1]; omega)
        · rw [h1] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          obtain ⟨n2, e2⟩ := nw_sub (o := 265) (len := 1) hnwS (by decide) (by decide)
          exact hin (by rw [show (265#64 : BitVec 64) = BitVec.ofNat 64 265 from rfl,
            inRange_toNat n2, e2]; omega)
        all_goals
          rw [h3] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          exact hn2 (by rw [← h24, inRange_toNat hnw3]; omega))
    (wLen.of_agree fun i hi ↦ patch_out (hlenN _ (inRange_off0 hi)))
    (by
      rw [← h24]
      refine (by simpa using wNb : WordAt st'.data.dmem (g 24) 1 (sC r.s c).seg.nbump).of_agree
        fun i hi ↦ patch_out (hnbN _ (inRange_off0 (by omega))))
    (by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← h24]
      refine wCell.of_agree fun i hi ↦ patch_out (hnbN _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega))
  have H2 := H1.nbumpInc hk2 (fun p hp ↦ (patch_out hp).symm) (by simpa using wNb2)
  have hsB := sB_other r.s hown
  have hSeg : r.Seg σc hc (sB r.s c) tbc st'.data := by
    rw [hsB]
    refine leaf_seg P hrs hrspA hA hS hm hok (by decide) (fun a ha ↦ ?_) (by rfl) (by rfl) H2
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
    have hq' : q = (3, 0, 1) ∨ q = (3, 4, 8) := by simpa [limPendS] using hq
    rcases hq' with rfl | rfl <;> rw [h3] at hb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;> dsimp only at hlo hhi <;>
      refine .inr (.inl ⟨_, hblk, ?_⟩) <;> rw [h24] at hnw3 hlo hhi <;>
      exact inRange_of_off hnwB (o := 8 * (sC r.s c).seg.pending.size) (k := 8) (by omega)
        ((inRange_toNat hnw3).2 ⟨by omega, by omega⟩)
  have h40 : gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] (A.envAt k g st.data) 40 =
      BitVec.ofNat 64 (sB r.s c).seg.pending.size := by
    show (Sym.bin .add .W64 (.var 36) (.lit 1)).eval (A.envAt k g st.data) = _
    rw [len1_eval (env := A.envAt k g st.data) h36, sB_pending_other r.s hown, (sC_pending r.s c).1]
  refine next (B := tagOf D it regt wst) (Q' := r.qTag c) hA hm hpc hok hcov hhi (by decide)
    (fresh2_none (by simp [tagOf, mkCut, rs0])) (fun q hq ↦ by simp [tagOf, mkCut] at hq) (by rfl)
    ⟨⟨h40, (Arith.Reads.RC.gOf_keep (by decide)).trans h90⟩, σc, hc, tbc, hSeg, trivial⟩


/-- **The pending count's store to `bump(c)`'s end**: the pending count pushed, `nbump` raised,
`bump(c)` done (`sB_other`); ghost 40 the pending counts' new length. The count's cell is the
low 32 bits of `x` (`trunc32 x` stored). -/
theorem pend_tag_of (B : r.BLoc c) {is it : Nat} {regss regt : List (Reg64 × Sym)}
    {wss wst : List Write}
    (hrspA : (pendSOf D is regss wss).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (pendSOf D is regss wss) (r.qPendS c) g st) {S : SState}
    (hm : Match ((pendSOf D is regss wss).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + it))
    (hok : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] (pendSOf D is regss wss)
      (tagOf D it regt wst) 3 S limPendS = true)
    (hwl : ∀ i < 8, findWrite 1 (64 + i) S.mem = some (.bin .add .W64 (.var 36) (.lit 1), i))
    (hwb : ∀ i < 1, findWrite 3 (0 + i) S.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i))
    {x : Sym} (hwc : ∀ i < 4, findWrite 3 (4 + i) S.mem = some (.un .trunc .W32 x, i))
    (hx : Sym.low .W32 (x.eval ((pendSOf D is regss wss).envAt k g st.data)) = BitVec.ofNat 32 c)
    (hwn : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (nbumpW.v, i)) :
    r.At k (tagOf D it regt wst) (r.qTag c)
      (gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] ((pendSOf D is regss wss).envAt k g st.data))
      st' :=
  pend_tag_b B hrspA hA hm hpc hok hwl hwb (fun _ h hb ↦ nbByte_eval h hb) hwc hx hwn

/-- **The pending count's store to `bump(c)`'s end**, the count's cell ghost 30's `trunc32`. -/
theorem pend_tag (B : r.BLoc c) {is it : Nat} {regss regt : List (Reg64 × Sym)}
    {wss wst : List Write}
    (hrspA : (pendSOf D is regss wss).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (pendSOf D is regss wss) (r.qPendS c) g st) {S : SState}
    (hm : Match ((pendSOf D is regss wss).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + it))
    (hok : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] (pendSOf D is regss wss)
      (tagOf D it regt wst) 3 S limPendS = true)
    (hwl : ∀ i < 8, findWrite 1 (64 + i) S.mem = some (.bin .add .W64 (.var 36) (.lit 1), i))
    (hwb : ∀ i < 1, findWrite 3 (0 + i) S.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i))
    (hwc : ∀ i < 4, findWrite 3 (4 + i) S.mem = some (.un .trunc .W32 (.var 30), i))
    (hwn : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (nbumpW.v, i)) :
    r.At k (tagOf D it regt wst) (r.qTag c)
      (gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] ((pendSOf D is regss wss).envAt k g st.data))
      st' := by
  obtain ⟨-, -, h30, -⟩ := hA.p
  refine pend_tag_of B hrspA hA hm hpc hok hwl hwb hwc ?_ hwn
  show Sym.low .W32 (g 30) = _
  rw [h30]
  exact Arith.Reads.low32_ofNat c

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
