module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Over
import ProverAsm.Model.Segments.MemInv

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the pending count

`ac` not the segment's own, after `Segment::over`:

- `over_pend`: `overRet` (9352) to `pendCut` (9363), the overlay cell's count raised
  (`SegHeld.countOver`), the pending counts with room;
- `over_grow`: the same with the pending counts full, `grow_one<(u8, u32)>` first;
- `pend_store`: `pendCut` to `pendStore` (9366);
- `pend_tag`: `pendStore` to the table's drain, the pending count pushed and `nbump` raised:
  `bump(ac)` done (`bump_other`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The model -/

theorem over_seg_pending {T : Type} (s : SegMem T) (c : Nat) :
    (s.over c).2.seg.pending = s.seg.pending ∧ (s.over c).2.seg.nbump = s.seg.nbump ∧
      (s.over c).2.mem = s.mem := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
    exact ⟨rfl, rfl, rfl⟩

theorem over_ensure_fst {T : Type} (s : SegMem T) {c : Nat} (h : s.own c = false) (i : Nat) :
    ((s.ensure i).over c).1 = (s.over c).1 := by
  rw [SegMem.over_fst _ (show (s.ensure i).own c = false from h), SegMem.over_fst _ h]
  rfl

namespace RC

variable [Kraken.Labels] (r : RC)

omit [Kraken.Labels] in
theorem sC_pending : r.sC.seg.pending = r.s.seg.pending ∧ r.sC.seg.nbump = r.s.seg.nbump ∧
    r.sC.seg.own = r.s.seg.own ∧ r.sC.mem.g = r.s.mem.g := by
  obtain ⟨h1, h2, h3⟩ := over_seg_pending r.s1 r.ac
  have ho := over_segOwn r.s1 r.ac
  unfold RC.sC SegMem.setSlot
  split
  · exact ⟨h1, h2, ho, by simp only [ProverAsm.Model.Execute.Mem.setCell]; rw [RC.sO, h3]; rfl⟩
  · exact ⟨h1, h2, ho, by rw [RC.sO, h3]; rfl⟩

omit [Kraken.Labels] in
/-- **`bump(ac)` on another cell**: the overlay cell's count raised (`sC`), the pending count
pushed, `nbump` raised. -/
theorem sB_other (hown : r.s.own r.ac = false) :
    r.sB = { r.sC with
      seg.pending := r.sC.seg.pending.push (r.sC.seg.nbump, r.ac)
      seg.nbump := r.sC.seg.nbump + 1 } := by
  rw [RC.sB, SegMem.bump_other _ _ hown]
  rfl

end RC

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- The overlay cell's count below `2^32` after one more. -/
theorem x0_fit (P : r.Pre) (hown : r.s.own r.ac = false) : r.x0.count + 1 < 2 ^ 32 := by
  have := P.pre.fit r.ac
  rw [show r.s.slot r.ac = r.s.over r.ac by simp [SegMem.slot, hown]] at this
  rw [RC.x0, RC.s1, over_ensure_fst _ hown]
  exact this

/-- **The overlay cell's count raised** at a leaf from `overRet` writing its count (region 3's
`24`) and the frame: the machine on its segment as `sC`, in the tables with the bucket's cell. -/
theorem count_over (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState} {σc : RtState}
    {hc : SegHdrs} {tbc : Option GPowHdr} (hA : r.At k overRet r.qOver g st)
    (hS : r.Seg σc hc r.sO tbc st.data) {i : Nat} (hi : i ≤ hc.x.over.mask)
    (hf : (hc.x.over.ctrl i).toNat < 0x80) (hkey : hc.x.over.key i = r.ac)
    (h23 : g 23 = bucketAt hc.x.overCtrl i + 8#64) (hown : r.s.own r.ac = false)
    {S : SState} {d1 : MachineData} (hm : Match (overRet.envAt k g st.data) S d1)
    {lim : List (Nat × Nat × Nat)} (hwl : writesWithin S lim = true)
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ q = (3, 24, 28))
    (hw : ∀ i' < 4, findWrite 3 (24 + i') S.mem = some (cntS, i')) :
    SegHeld σc d1.dmem r.c.sa (hc.setOver i { r.x0 with count := r.x0.count + 1 }) r.sC r.c.pg
      r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  obtain ⟨hg, -, -, -, hcell⟩ := hA.p
  have hrs : overRet.rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h0 : (overRet.envAt k g st.data).regions[0]? = some (r.c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h3 : (overRet.envAt k g st.data).regions[3]? = some (g 23, 32) := by rw [hreg]; rfl
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hfit := x0_fit P hown
  have hload : (Sym.load 3 24 4).eval (overRet.envAt k g st.data) = BitVec.ofNat 64 r.x0.count :=
    Reads.load_of (Env.base_eq h3) hcell.count
  have hcnt : WordAt d1.dmem (g 23 + BitVec.ofNat 64 24) 4 (r.x0.count + 1) :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 24) (n := 4) (by decide) (v := cntS) hw
      (cntS_eval hload hfit) (by show r.x0.count + 1 < 256 ^ 4; omega) (by decide)
  have hso := hm.sameOutside_within hA.wf hwl
  have hk := hm.kept_ro hA.wf
  have hown0 : r.sO.own r.ac = false := by rw [RC.sO, RC.s1]; unfold SegMem.own; rw [over_segOwn]; exact hown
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

/-- `overRet`'s facts, unpacked. -/
theorem over_facts {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k overRet r.qOver g st) :
    ∃ σc hc tbc i, r.Seg σc hc r.sO tbc st.data ∧ i ≤ hc.x.over.mask ∧
      (hc.x.over.ctrl i).toNat < 0x80 ∧ hc.x.over.key i = r.ac ∧
      g 23 = bucketAt hc.x.overCtrl i + 8#64 := by
  obtain ⟨-, -, -, ⟨σc, hc, tbc, hS, i, hi, hf, hkey, h23⟩, -⟩ := hA.p
  exact ⟨σc, hc, tbc, i, hS, hi, hf, hkey, h23⟩

omit [Host] in
theorem sC_own_g : r.sC.seg.own = r.sO.seg.own ∧ r.sC.mem.g = r.sO.mem.g := by
  obtain ⟨-, -, ho, hg⟩ := sC_pending r
  have h1 := over_segOwn r.s1 r.ac
  have h2 := (over_seg_pending r.s1 r.ac).2.2
  refine ⟨ho.trans (by rw [RC.sO, h1]; rfl), hg.trans (by rw [RC.sO, h2]; rfl)⟩

/-- The overlay cell's bytes (region 3 of `overRet`) are the segment's blocks'. -/
theorem over_segW {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} {d : MachineData}
    (hS : r.Seg σc hc r.sO tbc d) {i : Nat} (hi : i ≤ hc.x.over.mask)
    (hf : (hc.x.over.ctrl i).toNat < 0x80) {a : BitVec 64}
    (ha : InRange (bucketAt hc.x.overCtrl i + 8#64) 32 a) {g' : ProverAsm.Model.Segments.Segment} :
    SegW r.c.sa hc g' r.c.pg r.c.n a := by
  obtain ⟨blk, hblk, o, ho, hb8⟩ := over_cell_in hS.step.held hi hf
  have hnwB : NoWrap blk.1 blk.2 := hS.step.held.disj.1 _ (mem_segRegions hblk)
  rw [hb8] at ha
  exact .inr (.inl ⟨blk, hblk, inRange_of_off hnwB ho ha⟩)

/-- The pending counts' length and `nbump` at `overRet`, as the stages'. -/
theorem over_loads {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k overRet r.qOver g st)
    {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} (hS : r.Seg σc hc r.sO tbc st.data) :
    (Sym.load 1 64 8).eval (overRet.envAt k g st.data) = BitVec.ofNat 64 r.sC.seg.pending.size ∧
      (Sym.load 1 265 1).eval (overRet.envAt k g st.data) = BitVec.ofNat 64 r.sC.seg.nbump ∧
      (Sym.load 1 48 8).eval (overRet.envAt k g st.data) =
        BitVec.ofNat 64 hc.x.pending.cap.toNat ∧
      r.sC.seg.pending.size ≤ hc.x.pending.cap.toNat := by
  have L : SegLoads (overRet.envAt k g st.data) hc r.sO r.c.pgt r.c.n :=
    loads (more := [(23, 32)]) rfl hA.p.1 hS.step.held
  obtain ⟨h1, h2, -⟩ := over_seg_pending r.s1 r.ac
  obtain ⟨c1, c2, -⟩ := sC_pending r
  have e1 : r.sC.seg.pending = r.sO.seg.pending := c1.trans (by rw [RC.sO, h1]; rfl)
  have e2 : r.sC.seg.nbump = r.sO.seg.nbump := c2.trans (by rw [RC.sO, h2]; rfl)
  rw [e1, e2]
  exact ⟨L.plen, L.nbump, L.pcap, L.lt.2.2.2.2.2.2.2.2⟩

/-- **`overRet` to `pendCut`, room for the pending count**: the overlay cell's count raised. -/
theorem over_pend (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k overRet r.qOver g st) (hm : Match (overRet.envAt k g st.data) wOver.S0 st'.data)
    (hc : CondsOk (overRet.envAt k g st.data)
      [((SBool.cmp .eq .W64 (.load 1 64 8) (.load 1 48 8)).not, true)])
    (hpc : st'.pc = Host.addrOf (k + pendCut.i)) :
    r.At k pendCut r.qPend (gOf σPend (overRet.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hown, -, hcell⟩ := hA.p
  obtain ⟨σc, hc', tbc, i, hS, hi, hf, hkey, h23⟩ := over_facts hA
  obtain ⟨hok, hcov⟩ := ok_overPend
  have hrs : overRet.rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h3 : (overRet.envAt k g st.data).regions[3]? = some (g 23, 32) := by rw [hreg]; rfl
  have H1 := count_over P hA hS hi hf hkey h23 hown hm (FrameAddress.edgeOk2_lim hok)
    (by decide) (fun i' hi' ↦ by rw [mem_over0]; revert i'; decide)
  obtain ⟨eo, eg⟩ := sC_own_g (r := r)
  have hSeg : r.Seg σc (hc'.setOver i { r.x0 with count := r.x0.count + 1 }) r.sC tbc st'.data :=
    leaf_seg (sc' := r.sC) P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok (by decide)
      (fun a ha ↦ by
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
        have hq' : q = (3, 24, 28) := by simpa [limOver] using hq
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
  rw [l1, l3, eq64 (by omega) (by
    have := hc'.x.pending.cap.isLt; omega)] at hcond
  refine next hA hm hpc hok hcov (by decide) (by decide) (fresh2_none (by decide))
    (fun q hq ↦ by simp [pendCut, mkCut] at hq) rfl
    ⟨hown, ⟨σc, _, tbc, hSeg, by simp at hcond; show _ < hc'.x.pending.cap.toNat; omega⟩, l1, l2⟩

/-- **`overRet` to `pendCut`, the pending counts full**: the overlay cell's count raised, then
`grow_one<(u8, u32)>`, or a stop entry in it. -/
theorem over_grow (P : r.Pre) (hG : GrowOneSpecFor Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k overRet r.qOver g st) (hm : Match (overRet.envAt k g st.data) wOver.S1 st1.data)
    (hpc : Stop.Ok (overRet.envAt k g st.data) k st1 (.call Reads.RC.pendGrowLabel 9363)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      r.At k pendCut r.qPend (gC σPend [] [] (overRet.envAt k g st.data) st2.data) st2 ∨
        AtStop st2) st1 := by
  obtain ⟨hg, hdf, hown, -, hcell⟩ := hA.p
  obtain ⟨σc, hc', tbc, i, hS, hi, hf, hkey, h23⟩ := over_facts hA
  obtain ⟨hcall, hwl, hcov, hrdi, hrsp1⟩ := ok_overGrow
  have hrs : overRet.rs = rs0 ++ [(23, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h1 : (overRet.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by rw [hreg]; rfl
  have h3 : (overRet.envAt k g st.data).regions[3]? = some (g 23, 32) := by rw [hreg]; rfl
  have H1 := count_over P hA hS hi hf hkey h23 hown hm hwl (by decide)
    (fun i' hi' ↦ by rw [mem_over1]; revert i'; decide)
  obtain ⟨eo, eg⟩ := sC_own_g (r := r)
  obtain ⟨l1, l2, -, -⟩ := over_loads hA hS
  have hnw3 : NoWrap (g 23) 32 := hA.wf.noWrap 3 _ _ h3
  have hnwS : NoWrap r.c.sa 272 := hS.step.held.disj.1 _ List.mem_cons_self
  have hrdi1 : reg st1.data .rdi = r.c.sa + BitVec.ofNat 64 SegVec.pending.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (overRet.envAt k g st.data).base 1 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq h1]
    rfl
  refine callSeg (sc1 := r.sC) (sc' := r.sC) (ret := fun _ h' _ ↦ GrownVec .pending
      (hc'.setOver i { r.x0 with count := r.x0.count + 1 }) r.sC.seg h')
    P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hpc rfl hcall hrsp1 (by decide)
    (fun a ha ↦ by
      obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
      have hq' : q = (3, 24, 28) := by simpa [limOver] using hq
      subst hq'
      rw [h3] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact over_segW hS hi hf (by rw [← h23, inRange_toNat hnw3]; dsimp only at hlo hhi; omega))
    eo eg H1 rfl (fun _ h ↦ h)
    (fun m hm' ↦ growVec_seg .pending hG σc r.c.sa _ r.sC r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m
      hm') (fun h ↦ ⟨h, hrdi1⟩) rfl
    (fun a ha ↦ ⟨(1, 0, 272), by simp [climOverGrow], r.c.sa, 272, h1,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega⟩)
    (fun j hj b n hb i' hi' ↦ ?_) hcov (by decide) (by decide) rfl ?_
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
    refine ⟨fresh2_none (by decide), fun q hq ↦ by simp [pendCut, mkCut] at hq,
      hown, ⟨σ', _, tb', hS2, ?_⟩, l1, l2⟩
    exact hlt

omit [Host] in
/-- The pending counts' block, with room: a block of the tables. -/
theorem pend_block {hc : SegHdrs} {n : Nat} (hlt : n < hc.x.pending.cap.toNat) :
    (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks := by
  have hcap : hc.x.pending.cap ≠ 0#64 := fun e ↦ by rw [e] at hlt; simp at hlt
  rw [SegVec.blocks_split .pending hc]
  simp [SegVec.hdr, SegVec.size, VecHdr.block, hcap]

/-- **`pendCut` to `pendStore`**: the pending counts' pointer, the count's slot. -/
theorem pend_store (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k pendCut r.qPend g st) (hm : Match (pendCut.envAt k g st.data) wPend.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + pendStore.i)) :
    r.At k pendStore r.qPendS (gOf σPendS (pendCut.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hown, ⟨σc, hc, tbc, hS, hlt⟩, h36, h37⟩ := hA.p
  have hrs : pendCut.rs = rs0 ++ [] := rfl
  obtain ⟨hok, hcov⟩ := ok_pendStore
  obtain ⟨hSeg, -⟩ := leaf_seg0 P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok
  have L : SegLoads (pendCut.envAt k g st.data) hc r.sC r.c.pgt r.c.n := loads hrs hg hS.step.held
  set g' := gOf σPendS (pendCut.envAt k g st.data) with hg'
  have h39 : g' 39 = hc.x.pending.ptr := by
    show (Sym.load 1 56 8).eval _ = _
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h36' : (pendCut.envAt k g st.data).vars 36 = BitVec.ofNat 64 r.sC.seg.pending.size := h36
  have h24 : g' 24 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * r.sC.seg.pending.size) := by
    show (mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin]
    show (Sym.load 1 56 8).eval _ + BinOp.apply .mul .W64 ((pendCut.envAt k g st.data).vars 36) _ = _
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq, h36']
    exact congrArg _ (mul8_ofNat _)
  have hg2 : r.Gh g' := gh_of (k := k) (A := pendCut) (d := st.data) (by decide) hg
  refine next hA hm hpc hok hcov (by decide) (by decide)
    (fresh2_blockCell (more := []) P hSeg (by decide) rfl (by decide) (by decide) hg2
      (fun q hq ↦ by cases hq) (pend_block hlt) (o := 8 * r.sC.seg.pending.size)
      (by dsimp only; omega) h24) ?_ rfl ⟨hown, ⟨σc, hc, tbc, hSeg, hlt, h39⟩, h36, h37⟩
  intro q hq
  simp only [pendStore, mkCut, List.mem_singleton] at hq
  subst hq
  have hreg := regions_gh (k := k) (B := pendStore) (more := [(24, 8)]) rfl hg2 (d := st'.data)
  show (mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ =
    (pendStore.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
  rw [eval_mkAdd64, eval_mkBin, Env.base_eq (by rw [hreg]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show g' 39 + BinOp.apply .mul .W64 (g' 36) _ = g' 24
  rw [h39, h24, show g' 36 = g 36 from rfl, h36]
  exact congrArg _ (mul8_ofNat _)

/-- `nbump`'s byte, `trunc8 (zext8 nbump)`. -/
theorem nbByte_eval {env : Env} {b : Nat} (h37 : env.vars 37 = BitVec.ofNat 64 b) (hb : b < 2 ^ 8) :
    (Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))).eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, h37, UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- The cell's `u32`, `trunc32 ac`. -/
theorem acByte_eval {env : Env} {a : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.var 30)).eval env = BitVec.ofNat 64 a := by
  simp only [Sym.eval, h30]; exact trunc32 ha

/-- `len + 1` at 64 bits. -/
theorem len1_eval {env : Env} {a : Nat} (h36 : env.vars 36 = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.var 36) (.lit 1)).eval env = BitVec.ofNat 64 (a + 1) := by
  simp only [Sym.eval, h36]; exact Reads.add1_64 a

/-- **`pendStore` to the table's drain**: the pending count pushed, `nbump` raised:
`bump(ac)` done (`bump_other`). -/
theorem pend_tag (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k pendStore r.qPendS g st)
    (hm : Match (pendStore.envAt k g st.data) wPendS.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + (tagCut r.T).i)) :
    r.At k (tagCut r.T) r.qTag (gOf [] (pendStore.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hown, ⟨σc, hc, tbc, hS, hlt, h39⟩, h36, h37⟩ := hA.p
  have hrs : pendStore.rs = rs0 ++ [(24, 8)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have h3 : (pendStore.envAt k g st.data).regions[3]? = some (g 24, 8) := by rw [hreg]; rfl
  have hT : r.T ∈ [mulT, xorT] := by unfold RC.T tblOf; split <;> simp
  obtain ⟨hok, hcov⟩ := ok_pendTag r.T hT
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have L : SegLoads (pendStore.envAt k g st.data) hc r.sC r.c.pgt r.c.n := loads hrs hg H
  have hnb2 : r.sC.seg.nbump = 2 := (sC_pending r).2.1.trans P.pre.nbump
  have hacl := ac_lt P
  -- The count's slot: the pending counts' `ptr + 8 len`.
  have h24 : g 24 = hc.x.pending.ptr + BitVec.ofNat 64 (8 * r.sC.seg.pending.size) := by
    have hal := hA.m.aliases pendSlotS 3 0 (by decide)
    rw [Env.base_eq h3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show (mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin]
    show g 39 + BinOp.apply .mul .W64 (g 36) _ = _
    rw [h39, h36]
    exact congrArg _ (mul8_ofNat _)
  have hblk := pend_block hlt
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := r.sC.mem.g) hblk
  have hnwB : NoWrap hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) := H.disj.1 _ hmb
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hnw3 : NoWrap (g 24) 8 := hA.wf.noWrap 3 _ _ h3
  have h30 : (pendStore.envAt k g st.data).vars 30 = BitVec.ofNat 64 r.ac := hg.ac
  -- The words the leaf writes.
  have wLen : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 64) 8 (r.sC.seg.pending.size + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 64) (n := 8) (by decide)
      (fun i hi ↦ by rw [mem_pendS]; revert i; decide) (len1_eval h36)
      (by have := hc.x.pending.cap.isLt; show _ < 256 ^ 8; omega) (by decide)
  have wNb : WordAt st'.data.dmem (g 24 + BitVec.ofNat 64 0) 1 r.sC.seg.nbump :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 0) (n := 1) (by decide)
      (fun i hi ↦ by rw [mem_pendS]; revert i; decide) (nbByte_eval h37 (by rw [hnb2]; decide))
      (by rw [hnb2]; decide) (by decide)
  have wCell : WordAt st'.data.dmem (g 24 + BitVec.ofNat 64 4) 4 r.ac :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 4) (n := 4) (by decide)
      (fun i hi ↦ by rw [mem_pendS]; revert i; decide) (acByte_eval h30 hacl)
      (by show r.ac < 256 ^ 4; omega) (by decide)
  have wNb2 : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 265) 1 (r.sC.seg.nbump + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := nbumpW.v)
      (fun i hi ↦ by rw [mem_pendS]; revert i; decide) (nbumpS_eval L.nbump (by rw [hnb2]; decide))
      (by rw [hnb2]; decide) (by decide)
  have hso := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hk := hm.kept_ro hA.wf
  -- `nbump`'s byte is no byte of the count's slot.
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
  have H1 := H.pendPush (c := r.ac) hk1 hlt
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
      refine (by simpa using wNb : WordAt st'.data.dmem (g 24) 1 r.sC.seg.nbump).of_agree
        fun i hi ↦ patch_out (hnbN _ (inRange_off0 (by omega))))
    (by
      rw [show 8 * r.sC.seg.pending.size + 4 = 8 * r.sC.seg.pending.size + 4 from rfl,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← h24]
      refine wCell.of_agree fun i hi ↦ patch_out (hnbN _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega))
  have H2 := H1.nbumpInc hk2 (fun p hp ↦ (patch_out hp).symm) (by simpa using wNb2)
  have hsB : r.sB = { ({ r.sC with seg.pending := r.sC.seg.pending.push (r.sC.seg.nbump, r.ac) } :
      SegMem GPow) with seg.nbump := r.sC.seg.nbump + 1 } := sB_other r hown
  obtain ⟨-, -, eo, eg⟩ := sC_pending r
  have hSeg : r.Seg σc hc r.sB tbc st'.data := by
    rw [hsB]
    refine leaf_seg P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok (by decide)
      (fun a ha ↦ ?_) (by rfl) (by rfl) H2
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
    have hq' : q = (3, 0, 1) ∨ q = (3, 4, 8) := by simpa [limPendS] using hq
    rcases hq' with rfl | rfl <;> rw [h3] at hb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;> dsimp only at hlo hhi <;>
      refine .inr (.inl ⟨_, hblk, ?_⟩) <;> rw [h24] at hnw3 hlo hhi <;>
      exact inRange_of_off hnwB (o := 8 * r.sC.seg.pending.size) (k := 8) (by omega)
        ((inRange_toNat hnw3).2 ⟨by omega, by omega⟩)
  refine next hA hm hpc hok hcov (by decide) (by decide) (fresh2_none (by simp [tagCut, mkCut, rs0]))
    (fun q hq ↦ by simp [tagCut, mkCut] at hq) rfl ⟨σc, hc, tbc, hSeg, trivial⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
