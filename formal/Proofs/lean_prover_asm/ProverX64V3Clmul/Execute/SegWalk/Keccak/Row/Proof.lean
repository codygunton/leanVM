module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.OpTrans
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Fields
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: `RowSpec`

From the row's entry (8143) under `RowPre` the row's piece is `RowKit`'s over the frame
(`RC.Loc` from `RowPre`'s `MidL`, `keep_word` for the words it reloads), table `5` (`keccakT`):
the drain and the row's push (`RowKit.DC.row_runG` with `keccakD`, `keccakR`), the new chunk by
`push_mut` (`mid_run`), to 8256, where the row is there and the pc not yet advanced (`row_cut`), or to the back edge (9534) or a stop entry. At the back edge, `Next`: the
handler's `OpStep` from its entry is `MidL`'s (to the row's entry, `keccak_steps` pushed) then
the row's (`end_factsL`), composed by `OpStep.trans_rows`, `keccak_steps`' block carried over;
`keccak_steps` kept by the row (`lanesStep_agree`, `OpStep.keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- A region apart from the machine's regions holds no byte a call on the machine writes
(`SegW`). -/
theorem not_segW {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
    {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {z : Region} (hznw : NoWrap z.1 z.2)
    (hz : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart z.1 z.2 r.1 r.2) {p : BitVec 64}
    (hp : InRange z.1 z.2 p) : ¬ SegW sa h s.seg pg n p := by
  have hdisj := H.disj
  have greg : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, ¬ InRange x.1 x.2 p := fun x hx hin ↦
    not_inRange_of_apart' hznw (hdisj.1 x hx) (hz x hx) hp hin
  rintro (h' | ⟨b, hb, hin⟩ | ⟨kc, hkc, -, hin⟩)
  · exact greg _ List.mem_cons_self h'
  · exact greg b (mem_segRegions hb) hin
  · have hj : kc / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
    have hpm : (pg (kc / pageCells), cellBytes * pageCells) ∈
        segRegions sa ga pgt n pg h gh s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
    exact greg _ hpm (inRange_of_off (hdisj.1 _ hpm) (o := cellBytes * (kc % pageCells))
      (k := cellBytes) (by
        have := Nat.mod_lt kc (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin)

/-- **The row's piece over the frame** (`RC.Loc`), from `RowPre`'s `MidL`. -/
theorem row_loc {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    {lanes : KeccakState} {v : RowV} {s : SegMem GPow} {m : MachineData} (hpre : Pre c mo tail b8 cap out x flags la hk ks) (M : RowPre c la hk ks lanes v s m)
    {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr} (hRA : RowsAt σ' m.dmem c.R s.seg c.rs) (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hFr : FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb') (hlk : ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) (hoff : RowsOff c h' s tb') :
    (⟨c, fw c, s, m, σ', h', tb'⟩ : RC).Loc :=
  have HO := hpre.toOpPre
  { mid := M.toOpEnd
    rows := hRA
    on := hOn
    fr := hFr
    lk := hlk
    off := hoff
    own := M.own
    ownPaged := HO.ownPaged
    align := M.align
    segW := M.segW
    pendW := keep_word HO M.toOpEnd (by decide) (by decide) hpre.frameW.pendW
    fixW := keep_word HO M.toOpEnd (by decide) (by decide) hpre.frameW.fixW
    pcW := keep_word HO M.toOpEnd (by decide) (by decide) HO.opLocals.pc32 }

/-- **The drain and the row's push** (8143) to a cut after it. -/
theorem row_to {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk hk' : VecHdr} {ks : Array KeccakState} (hC : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {v : RowV} {s : SegMem GPow} {m : MachineData}
    (hpre : Pre c mo tail b8 cap out x flags la hk ks) (hside : Side c) (M : RowPre c la hk ks lanes v s m) (hrm : Room ρ s 1 1) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (hOS : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ' h' s tb'
      (rowBlocks c.rs ++ hk'.block lanesBytes) c.m0 m)
    (P : (⟨c, fw c, s, m, σ', h', tb'⟩ : RC).Loc) {B : Cut2} (Z : RowTo keccakT B) :
    Eventually ρ.tr (fun st ↦ (∃ g, (⟨⟨c, fw c, s, m, σ', h', tb'⟩, keccakT, keccakOk, s, rfl⟩ : DC).At k B
      (⟨⟨c, fw c, s, m, σ', h', tb'⟩, keccakT, keccakOk, s, rfl⟩ : DC).qEnd g st) ∨ ρ.Stp st) ⟨m, Host.addrOf (k + 8143)⟩ := by
  let r : RC := ⟨c, fw c, s, m, σ', h', tb'⟩
  let d : DC := ⟨r, keccakT, keccakOk, s, rfl⟩
  have hTr : d.T = keccakT := rfl
  have Pd : d.Loc := P
  have hrl : d.nR < 2 ^ 32 := by
    show s.seg.rows 5 < 2 ^ 32
    rw [M.rowsEq]; exact hside.rows 5
  -- the entry: the drain's start
  have hregs : ∀ q ∈ keccakT.tagRegs, r.m.regs.get64 q.1 =
      q.2.eval ((tagCut keccakT).envAt k (r.gE fun _ ↦ 0) r.m) := by
    intro q hq
    simp only [keccakT, List.mem_singleton] at hq
    subst hq
    show m.regs.get64 .rbx = ((tagCut keccakT).envAt k (r.gE fun _ ↦ 0) m).base 1 +
      BitVec.ofInt 64 0
    rw [(RC.base_gh (k := k) (B := tagCut keccakT) (more := []) rfl (RC.gE_gh P _) (d := m)).2.1,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact M.rbx
  have hA : d.At k (tagCut keccakT) (d.qTag k) (r.gE fun _ ↦ 0)
      ⟨m, Host.addrOf (k + 8143)⟩ :=
    RC.entry_at P (D := keccakT.dirty) (i := keccakT.tag) (regs := keccakT.tagRegs) (ws := [])
      (fun _ ↦ 0) hregs (fun _ h ↦ by cases h)
      ⟨⟨r.σ, r.h, r.tb, P.seg, trivial⟩,
        (RC.loads (k := k) (B := tagCut keccakT) (more := []) rfl (RC.gE_gh P _) P.on.held).plen⟩
  have hU : Under ρ k d.ctx := hp.later hpre.readsOff hOS M.ranges hrm
  exact (DC.row_runG hU.ok hU.full hU.hin rfl Pd hU.code hTr keccakD keccakR Z hC.fixup hrl
    (mid_run hU Pd hTr hrl hC.budget hC.krowPushMut) hA)

/-- **The row that the push makes has the words `v`**, at any cut after it. -/
theorem row_new {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    {lanes : KeccakState} {v : RowV} {s : SegMem GPow} {m : MachineData} (hpre : Pre c mo tail b8 cap out x flags la hk ks) (hside : Side c) (M : RowPre c la hk ks lanes v s m)
    {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr} (P : (⟨c, fw c, s, m, σ', h', tb'⟩ : RC).Loc) {d' : DataMem} {xT : RowTable}
    (hNew : ∀ fs, (⟨⟨c, fw c, s, m, σ', h', tb'⟩, keccakT, keccakOk, s, rfl⟩ : DC).Src fs → RowNew m.dmem d' c.rs (Function.update c.rs 5 xT) 5 fs) :
    RowNew c.m0.dmem d' c.rs (Function.update c.rs 5 xT) 5 (kFields c.pc c.fp c.cnt v) :=
  have HO := hpre.toOpPre
  (rowNew_fields (fun t ht ↦ mapped_byte P.fr.mapped (RC.Loc.frame_byte P (by omega)).2) M.rowP
    (hNew _ (krow_src (r := ⟨⟨c, fw c, s, m, σ', h', tb'⟩, keccakT, keccakOk, s, rfl⟩) P rfl M.rowP (lt_trans (Nat.lt_succ_self _) hside.pcNext) hside.cntLt
      (keep_word HO M.toOpEnd (by decide) (by decide) HO.opLocals.fp32)
      (keep_word HO M.toOpEnd (by decide) (by decide) HO.opLocals.cnt)))).from_entry
    HO.rows.tables M.rowsKept

/-- **The row is pushed** (8143 → 8256): the tables with the row, its words `v`; the pc not yet advanced. -/
theorem row_cut {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr} {ks : Array KeccakState} (hC : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {v : RowV} {s : SegMem GPow} {m : MachineData}
    (hpre : Pre c mo tail b8 cap out x flags la hk ks) (hside : Side c) (M : RowPre c la hk ks lanes v s m) (hrm : Room ρ s 1 1) :
    Eventually ρ.tr (fun st ↦ ρ.Stp st ∨ (st.pc = Host.addrOf (k + 8256) ∧ ∃ σ' rs', RowsAt σ' st.data.dmem c.R (s.row 5).seg rs' ∧
      RowNew c.m0.dmem st.data.dmem c.rs rs' 5 (kFields c.pc c.fp c.cnt v))) ⟨m, Host.addrOf (k + 8143)⟩ := by
  obtain ⟨σ', h', tb', hk', hOS, hRA, hOn, hFr, hlk, hoff, -⟩ := M.step
  have P := row_loc hpre M hRA hOn hFr hlk hoff
  refine (row_to hp hC hpre hside M hrm hOS P keccakIn).monoR fun st hst ↦ ?_
  rcases hst with ⟨g, hE⟩ | hst
  · obtain ⟨b, σc, xT, -, RA, -, -, hNew⟩ := DC.end_factsL (r := ⟨⟨c, fw c, s, m, σ', h', tb'⟩, keccakT, keccakOk, s, rfl⟩) P hE
    rw [DC.sR_eq] at RA
    exact .inr ⟨hE.pc, σc, _, RA, row_new hpre hside M P hNew⟩
  · exact .inl hst

/-- **`KECCAK`'s row** (8143 → 9534): `Machine::row(5)`, the `Krow` pushed to table `5`, the pc
advanced. -/
theorem row_spec {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr}
    {ks : Array KeccakState} (hC : SegKeccakCallees ρ c.rt c.S) : RowSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes v s m hpre hside M hrm
  obtain ⟨σ', h', tb', hk', hOS, hRA, hOn, hFr, hlk, hoff, hLS, hBL, hAr, hLoff, hLT, hNO⟩ :=
    M.step
  have HO := hpre.toOpPre
  let r : RC := ⟨c, fw c, s, m, σ', h', tb'⟩
  have P : r.Loc := row_loc hpre M hRA hOn hFr hlk hoff
  let d : DC := ⟨r, keccakT, keccakOk, s, rfl⟩
  have hTr : d.T = keccakT := rfl
  have Pd : d.Loc := P
  refine (row_to hp hC hpre hside M hrm hOS P keccakR.toRow).monoR fun st hst ↦ ?_
  rcases hst with ⟨g, hE⟩ | hst
  swap
  · exact .inr hst
  refine .inl ⟨hE.pc, ?_⟩
  obtain ⟨hg, hdf, -⟩ := hE.p
  obtain ⟨b, σc, xT, -, RA, OS, hTA, hNew⟩ := DC.end_factsL Pd hE
  -- the row's fields
  have hrow := row_new hpre hside M P hNew
  have hsR : d.sR = s.row 5 := d.sR_eq
  rw [hsR] at RA OS
  have hrs : (endCut keccakT).rs = rs0 ++ [] := rfl
  have hrsp : rspOf m = c.R := M.rsp
  -- the frame at the end: the handler's entry's off `fw`
  have endKeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = c.m0.dmem.get? p := fun p hf hn ↦ by
    have hO : ¬ d.O p := DC.frame_not_O Pd hf
    have hU : ¬ Unm d.m p := not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
    rw [hE.frame p fun h ↦ by
      rcases h with h | (h | h) | h | h
      · exact hn (dirty_fw Pd HO hg hf h)
      · exact hO h
      · exact hU h
      · exact hO h
      · exact hU h]
    exact M.keep p hf hn
  -- the blocks
  have hkpos : ∀ y ∈ hk'.block lanesBytes, 0 < y.2 := fun y hy ↦ block_pos (by decide) hy
  have hLo := fun y (hy : y ∈ hk'.block lanesBytes) ↦ hLoff y (List.mem_cons_of_mem _ hy)
  have hla2 := hOn.rt.2.2.1
  have hX : ∀ y ∈ hk'.block lanesBytes, y ∈ σ'.live ∧ y ∉ h'.blocks ∧ y ∉ rowBlocks c.rs :=
    fun y hy ↦ ⟨(hBL y hy).1, fun h1 ↦ by
      have := apart_self_pos ((hLo y hy).2.2.1 y (mem_segRegions h1))
      have := hkpos y hy; omega, fun h1 ↦ by
      have := apart_self_pos (hAr y hy y h1)
      have := hkpos y hy; omega⟩
  -- a byte of `keccak_steps`' block or 24 bytes, at the row's entry
  have hzfacts : ∀ z ∈ (la, 24) :: hk'.block lanesBytes, NoWrap z.1 z.2 ∧
      Mapped m.dmem z.1 z.2 ∧ (∀ p, InRange z.1 z.2 p → ¬ σ'.own p) ∧
      (∀ p, InRange z.1 z.2 p → ¬ InRegions (rowBlocks c.rs) p) := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hpre.lanes.noWrap, la_later HO hpre.lanes hOS, fun p hp ho ↦
        hNO p ⟨_, List.mem_singleton_self _, hp⟩ ho, fun p hp ⟨y, hy, hin⟩ ↦
        not_inRange_of_apart' hpre.lanes.noWrap (HO.rows.live y hy).2.2
          (hpre.lanes.rows _ List.mem_cons_self y hy) hp hin⟩
    · refine ⟨(hBL z hz).2.2, (hBL z hz).2.1, fun p hp ↦ not_own_of_live hla2 (hBL z hz).1 hp,
        fun p hp ⟨y, hy, hin⟩ ↦ not_inRange_of_apart' (hBL z hz).2.2 (hRA.live y hy).2.2
          (hAr z hz y hy) hp hin⟩
  -- `keccak_steps` apart from the row's new tables' and `TABLE`'s blocks
  have hap : ∀ y ∈ hk'.block lanesBytes, ∀ z ∈ b.h1.blocks ++ tableNew tb' b.tb1,
      Apart y.1 y.2 z.1 z.2 := by
    intro y hy z hz
    obtain ⟨hnw, hm, hno, hnr⟩ := hzfacts y (List.mem_cons_of_mem _ hy)
    rcases List.mem_append.1 hz with hz | hz
    · exact OpStep.apart_regions hOn.held OS (x := y) hnw (hkpos y hy) hm
        (fun i hi ↦ hno _ (inRange_off0 hi)) hnr (hLo y hy).2.2.1 z (mem_segRegions hz)
    · obtain ⟨-, x', hx', hzx⟩ := mem_tableNew hz
      have hoff := OffTable.of_opStep OS (x := y) hnw (hkpos y hy) hm hno
        (fun p hp hc ↦ hc.elim (fun ⟨w, hw, hin⟩ ↦ not_inRange_of_apart' hnw
            (hOn.held.disj.1 w (mem_segRegions hw)) ((hLo y hy).2.2.1 w (mem_segRegions hw))
            hp hin)
          (hnr p hp))
        (fun q hq ↦ by
          rw [List.mem_singleton.1 hq]; exact hLT y (List.mem_cons_of_mem _ hy))
      exact (hoff y List.mem_cons_self).2 x' hx' z hzx
  have hs := OpStep.trans_rows M.entry.2.1 M.entry.2.2 hOS OS M.own
    (by rw [hrsp, M.entry.1])
    (fun y hy ↦ (List.mem_append.1 hy).elim (fun h ↦ (HO.rows.live y h).1)
      fun h ↦ (hpre.lanes.live y h).1)
    (fun y hy ↦ DC.rb_pos (r := d) hy) hX hap (fun y hy z hz ↦ hTA c.tb y hy z hz)
  -- `keccak_steps` kept by the row
  have hkeep : ∀ p, InRange la 24 p ∨ InRegions (hk'.block lanesBytes) p →
      st.data.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨z, hz, hin⟩ : ∃ z ∈ (la, 24) :: hk'.block lanesBytes, InRange z.1 z.2 p := by
      rcases hp with hp | ⟨y, hy, hin⟩
      · exact ⟨_, List.mem_cons_self, hp⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hin⟩
    obtain ⟨hnw, hm, hno, hnr⟩ := hzfacts z hz
    obtain ⟨hzF, hzS, hzR, -⟩ := hLoff z hz
    refine OS.keeps (mapped_byte hm hin) (hno p hin) (not_segW hOn.held hnw hzR hin)
      (fun ht ↦ ?_) (fun hw ↦ ?_) (hnr p hin)
    · rcases ht with ht | ⟨x', hx', ⟨w, hw, hinw⟩⟩
      · exact not_inRange_of_apart' hnw hOn.held.table.2.1 (hLT z hz).1 hin ht
      · have hx2 : tb' = some x' := hx'
        exact not_inRange_of_apart' hnw
          (hla2.2.2 w (SegHeld.table_live (hx2 ▸ hOn.held) hw)).2.1
          ((hLT z hz).2 x' hx' w hw) hin hinw
    · rcases hw with hw | hw
      · have e : c.R - 8#64 - BitVec.ofNat 64 c.S = rspOf m - BitVec.ofNat 64 (c.S + 8) := by
          rw [hrsp, BitVec.ofNat_add]; ring
        have hnwS := stack_noWrap hOn.rt.1
        have e16 : c.S + 8 + 8 = c.S + 16 := by omega
        rw [e16] at hnwS
        rw [e] at hzS
        change InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) p at hw
        rw [e16] at hw
        exact not_inRange_of_apart' hnw hnwS hzS hin hw
      · exact not_inRange_of_apart' hnw hFr.noWrap hzF hin hw
  refine ⟨⟨RC.rsp_at hrs rfl hE, hdf, endKeep, ((hE.m.regs .r15 _ rfl).trans
    (hE.fixed.regs .r15)).trans M.r15⟩, ?_, ?_, ⟨σc, b.h1, b.tb1, _, hk', ?_, RA,
      lanesStep_agree hLS hkeep, fun y hy z hz ↦ ?_, hrow⟩⟩
  · show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
    rw [hE.m.regs .rbp _ rfl]
    show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (g 33)) (BitVec.ofNat 64 1)).toNat %
      2 ^ 32 = _
    rw [hg.pc]
    exact pc1_eval hside.pcNext
  · refine HO.opLocals.fp32.of_agree fun i hi ↦ ?_
    rw [show (124#64 : BitVec 64) = BitVec.ofNat 64 124 from rfl, add_lit_ofNat]
    have hself : InRange (c.R + BitVec.ofNat 64 (124 + i)) 1 (c.R + BitVec.ofNat 64 (124 + i)) := by
      have := inRange_off0 (b := c.R + BitVec.ofNat 64 (124 + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact endKeep _ ((Arith.frame_range HO.toHFrame (o := 124 + i) (k := 1) (by decide)
      (by omega)).2.2 _ hself) (not_fw HO (by omega) fun q hq ↦ by
        have := (show ∀ q ∈ fwOffs, 128 ≤ q.1 ∨ q.1 + q.2 ≤ 124 by decide) q hq; omega)
  · refine hs.mono fun p hp ↦ ?_
    rcases hp with h | h | h
    · exact h
    · refine .inl (.inl ?_)
      change InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) p at h
      unfold scratchRet
      rwa [hrsp, ← M.entry.1] at h
    · exact .inl (.inr h)
  · -- `keccak_steps`' block apart from the new rows' blocks
    obtain ⟨hnw, hm, hno, hnr⟩ := hzfacts y (List.mem_cons_of_mem _ hy)
    rcases OS.handed z (List.mem_append_right _ hz) with hz' | hd
    · rcases List.mem_append.1 hz' with hz' | hz'
      · exact (hLo y hy).2.2.1 z (mem_segRegions hz')
      · exact hAr y hy z hz'
    · refine apart_handed (x := y) hnw (hkpos y hy) hm hno (fun p hp hc ↦ ?_) hd
        (rowBlocks_pos _ hz)
      rcases hc with ⟨w, hw, hinw⟩ | hc
      · exact not_inRange_of_apart' hnw (hOn.held.disj.1 w (mem_segRegions hw))
          ((hLo y hy).2.2.1 w (mem_segRegions hw)) hp hinw
      · exact hnr p hp hc

end

#guard_axioms row_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
