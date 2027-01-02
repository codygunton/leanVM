module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE1
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Stop
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac
import ProverAsm.Runtime.X64.AllocStop

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: the drain's end to the last chunk

From the drain's end (`drainedCut`, 8192) to the last chunk's header (`hdrCut`, 8226), table `5`'s
own way: the drain's end stages the row's bytes at `528(%rsp)` and clears `nbump`; if the row's
index is a multiple of `2^14`, `malloc` of a chunk (null: `stop10706`), its header staged at
`1536(%rsp)` and pushed onto the chunks' `Vec` by `Vec<Vec<Krow>>::push_mut` (`KrowPushMutE`),
which returns to `pmCut` (8219); from there, as from the drain's end's other way, the last chunk's
header.

- `staged`: a leaf's staged bytes are the row's words' at the piece's entry;
- `drained_hdr`, `drained_mret`: the drain's end's two leaves;
- `mret_stop`, `mret_pm`: after `malloc`, null or `push_mut`;
- `pm_hdr`: `push_mut`'s return to the last chunk's header;
- `mid_run`: the drain's end to the last chunk's header or a stop entry, `RowKit.DC.row_runG`'s
  `mid`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.RowKit.DC
open ProverX64V3Clmul.Shim.Callees.PushGrow (KrowPushMutSpec PushPre PushPost krowPushMutSym)

/-! ## Bytes -/

public section

/-- The bytes of mapped memory are `bytesOf`'s. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) := fun i hi ↦ by
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  cases e : d.get? (a + BitVec.ofNat 64 i) with
  | none => have := h i hi; rw [e] at this; cases this
  | some x => rfl

/-- A list's first part. -/
theorem bytesAt_left {d : DataMem} {a : BitVec 64} {l1 l2 : List UInt8}
    (h : BytesAt d a (l1 ++ l2)) : BytesAt d a l1 := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

/-- **A word copied after `l1`**: `d`'s word at `a + o`, inside the `n` mapped bytes from `a` that
`d'` holds after `l1`. -/
theorem wordAt_appended {d d' : DataMem} {p a : BitVec 64} {l1 : List UInt8} {n o w v : Nat}
    (hb : BytesAt d' p (l1 ++ bytesOf d a n)) (hm : Mapped d a n) (how : o + w ≤ n)
    (hw : WordAt d (a + BitVec.ofNat 64 o) w v) :
    WordAt d' (p + BitVec.ofNat 64 (l1.length + o)) w v := by
  refine wordAt_move hw fun i hi ↦ ?_
  rw [add_lit_ofNat, add_lit_ofNat, hb _ (by simp [NativeRustcX64.bytesOf]; omega),
    List.getElem_append_right (by omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range,
    show l1.length + o + i - l1.length = o + i by omega]
  cases e : d.get? (a + BitVec.ofNat 64 (o + i)) with
  | none => have := hm (o + i) (by omega); rw [e] at this; cases this
  | some x => rfl

end

/-! ## The new chunk's facts -/

@[expose] public section

/-- **After `push_mut`**: table `5` before the row's push (`PreOk`), the new chunk among its
chunks. -/
def qPm [Host] (r : DC) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ b σc y, r.PreOk d b σc y

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : DC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- Table `5`'s numbers. -/
theorem t5 (hTr : r.T = keccakT) : r.t = 5 := by
  show r.T.t = 5
  rw [hTr]; rfl

omit [Host] in
theorem cb5 (hTr : r.T = keccakT) : r.cb = 2883584 := by
  show chunkRows * rowBytes r.t = _
  rw [t5 hTr]; rfl

/-- **A frame byte past the tables' bytes** is the push's own write. -/
theorem pw_hi (P : r.Loc) {o n : Nat} (ho : 1456 ≤ o) (hn : 0 < n) (hon : o + n ≤ 2800) {a : BitVec 64}
    (ha : InRange (r.c.R + BitVec.ofNat 64 o) n a) : r.PW a := by
  have h8 : 8 ≤ r.c.R.toNat := (RC.frame_nums P).1
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 := (RC.frame_nums P).2.1
  have htop : r.c.R.toNat + 2800 ≤ 2 ^ 64 := (RC.frame_nums P).2.2
  have eo : (r.c.R + BitVec.ofNat 64 o).toNat = r.c.R.toNat + o :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have h1 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eo]; omega)).1 ha
  rw [eo] at h1
  refine .inr ⟨?_, fun u hu _ hu' ↦ ?_⟩
  · show InRange (r.c.R - 8#64) 2808 a
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]; omega
  · have hle := (show ∀ u < 6, rowsOff u ≤ 1424 by decide) u hu
    have eu : (r.c.R + BitVec.ofNat 64 (rowsOff u)).toNat = r.c.R.toNat + rowsOff u :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eu]; omega)).1 hu'
    rw [eu] at this; omega

omit [Host] in
/-- The drain's end's writes are its `DrainedLim`. -/
theorem limDrK_ok : DrainedLim limDrK := fun q hq ↦ by
  simp only [limDrK, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp

omit [Host] in
theorem limDrK0_ok : DrainedLim ((0, 0, 8) :: limDrK) := fun q hq ↦ by
  simp only [limDrK, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp

/-- **The bytes a leaf of the drain's end stages** (`DT.stg`) are the piece's entry's at their
source, `2080(%rsp)`. -/
theorem staged (P : r.Loc) (hTr : r.T = keccakT)
    (hA : r.At k (drainedCut keccakT) r.qDrained g st) {S : SState} {d : MachineData}
    (hm : Match ((drainedCut keccakT).envAt k g st.data) S d)
    (hw : ∀ j < 19, ∀ i < 8, findWrite 0 (536 + 8 * j + i) S.mem =
      some (.load 0 (2088 + 8 * j) 8, i)) :
    ∀ s ∈ r.T.stg, ∀ i < s.2.2, d.dmem.get? (r.c.R + BitVec.ofNat 64 (s.1 + i)) =
      r.m.dmem.get? (r.c.R + BitVec.ofNat 64 (s.2.1 + i)) := by
  intro s hs i hi
  rw [hTr] at hs
  obtain rfl : s = (528, 2080, 152) := List.mem_singleton.1 hs
  dsimp only at hi ⊢
  obtain ⟨j, b, hb, e⟩ : ∃ j b, b < 8 ∧ i = 8 * j + b :=
    ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  have hj : j < 19 := by omega
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := RC.env_gh (k := k) (B := drainedCut keccakT) (more := []) rfl hg (d := st.data)
  -- the source's word at the piece's entry and at the drain's end
  have w0 : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 (2080 + 8 * j)) 8
      (wordOf r.m.dmem (r.c.R + BitVec.ofNat 64 (2080 + 8 * j)) 8) :=
    ⟨fun t ht ↦ by
      rw [add_lit_ofNat]
      exact mapped_byte P.fr.mapped (RC.Loc.frame_byte P (by omega)).2, rfl⟩
  have w1 := RC.At.keepWord P (B := drainedCut keccakT) rfl hA w0 (by omega)
    ((by decide : ∀ j < 19, dirtyMiss (drainedCut keccakT).dirty (2080 + 8 * j) 8 = true) j hj)
  have hv := Arith.Reads.load_of (Env.base_eq h0) (FrameAddress.frameW w1)
  rw [show 2080 + 8 * j + 8 = 2088 + 8 * j by omega] at hv
  have hlt := FrameAddress.wordAt_lt w0
  have w2 := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm h0 (off := 536 + 8 * j) (n := 8) (by omega) (hw j hj)
    hv hlt le_rfl
  rw [show 536 + 8 * j = 528 + 8 * j + 8 by omega, Nat.add_comm (528 + 8 * j) 8, BitVec.ofNat_add,
    ← BitVec.add_assoc, BitVec.sub_add_cancel] at w2
  have hx := FrameAddress.toNat_ofNat_lt (lt_of_lt_of_eq hlt (by norm_num))
  rw [e, ← Nat.add_assoc, ← Nat.add_assoc, FrameAddress.known_of_wordAt w2 hx b hb,
    FrameAddress.known_of_wordAt w0 hx b hb]

/-- **The drain's end, no new chunk**: to the last chunk's header. -/
theorem drained_hdr (P : r.Loc) (hTr : r.T = keccakT)
    {st' : MachineState} (hA : r.At k (drainedCut keccakT) r.qDrained g st)
    (hm : Match ((drainedCut keccakT).envAt k g st.data) wDrained.S0 st'.data)
    (hc : CondsOk ((drainedCut keccakT).envAt k g st.data) [(chunkNC, true)])
    (hpc : st'.pc = Host.addrOf (k + (hdrCut keccakT).i)) :
    r.At k (hdrCut keccakT) r.qHdr
      (gOf (σHdr keccakT) ((drainedCut keccakT).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -, h45⟩ := hA.p
  set E := (drainedCut keccakT).envAt k g st.data with hE
  have hrs : (drainedCut keccakT).rs = rs0 ++ [] := rfl
  have hchk := ok_new
  simp only [newKChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hok, hcov⟩, hhb⟩, -⟩ := hchk
  have hz : chunkC.eval E = false := by
    have h1 : (!chunkC.eval E) = true := hc.1
    simpa using h1
  rw [chunkC_eval (x := r.nR) (by rw [show E.vars 45 = g 45 from rfl, h45, r.rowsD])] at hz
  have hmod : r.nR % chunkRows ≠ 0 := of_decide_eq_false hz
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
  obtain ⟨σ1, h1, tb1, hS1⟩ := drained_seg P hA hm hk limDrK_ok hso mem_drained.1
  have hr' : rspOf st'.data = r.c.R := by
    rw [leaf_rsp hrs hg hm mem_drained.2.2.1]; exact BitVec.sub_add_cancel _ _
  let b : PB := ⟨σ1, h1, tb1, st'.data⟩
  have hb : r.BaseOk b := ⟨hS1, hr', hm.df.trans hdf, staged P hTr hA hm mem_staged.1⟩
  have H := Push.init P hb
  obtain ⟨RA, -⟩ := hb.rows P
  have hTa : RowTableAl st'.data.dmem r.tA r.xT := RA.tables r.t r.Tok.ht
  have hcnt : r.xT.count = r.nR := (RA.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
  have pre := preRow_of hTa hcnt hmod
  obtain ⟨hptr, hlen, hle⟩ := drained_outer P hTr hA
  have hL : r.L = r.nR / chunkRows + 1 := pre.nChunks
  have hcap : r.xT.outer.cap ≠ 0 := fun h0 ↦ by
    have : r.xT.outer.cap.toNat = 0 := by rw [h0]; rfl
    have h2 : r.nR / chunkRows + 1 ≤ r.xT.outer.cap.toNat := hL ▸ hle
    rw [this] at h2
    exact Nat.not_succ_le_zero _ h2
  set g' := gOf (σHdr keccakT) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := drainedCut keccakT) (d := st.data) (by rfl) hg
  have hLt : r.L < 2 ^ 64 := by have := r.xT.outer.cap.isLt; omega
  have h29 : g' 29 = r.xT.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) :=
    (gOf_of rfl).trans (lastHdr_eval hptr (by rw [hlen, hL]) (by omega))
  have h50 : g' 50 = g' 29 := (gOf_of rfl).trans (gOf_of rfl).symm
  have hreg := RC.regions_gh (k := k) (B := hdrCut keccakT) (more := [(29, 24)]) rfl hg2
    (d := st'.data)
  refine RC.next hA hm hpc hok hcov hhb (by rfl)
    (fresh2_nb (more := []) P hb H (B := hdrCut keccakT) (j := 29) (len := 24) (by decide) rfl
      ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) (y := (r.xT.outer.ptr, 24 * r.xT.outer.cap.toNat))
      (List.mem_append_left _ (by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]))
      (o := 24 * (r.nR / chunkRows)) (by dsimp only; omega) h29) ?_ rfl
    ⟨b, σ1, r.xT, ⟨hb, H, pre, List.prefix_refl _⟩, h29⟩
  -- the aliases: the last chunk's header and its end
  intro q hq
  simp only [hdrCut, mkCut, lastAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb3 : ((hdrCut keccakT).envAt k g' st'.data).base 3 = g' 29 :=
    Env.base_eq (by rw [hreg]; rfl)
  rcases hq with rfl | rfl
  · show g' 50 = _ + BitVec.ofInt 64 0
    rw [hb3, h50, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))).eval _ = _ + BitVec.ofInt 64 24
    rw [eval_mkAdd64, eval_mkBin, hb3, h29]
    show g' 53 + BinOp.apply .mul .W64 (g' 52) (BitVec.ofNat 64 8) = _
    have h53 : g' 53 = (Sym.load 0 (keccakT.off + 16) 8).eval E := gOf_of rfl
    have h52 : g' 52 = (n3Of (Sym.load 0 (keccakT.off + 24) 8)).eval E := gOf_of rfl
    rw [h53, h52, hptr]
    show r.xT.outer.ptr + BinOp.apply .mul .W64 (BinOp.apply .add .W64
      ((Sym.load 0 (keccakT.off + 24) 8).eval E)
      (BinOp.apply .mul .W64 ((Sym.load 0 (keccakT.off + 24) 8).eval E) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = _
    rw [hlen, n3_8, BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, hL]
    congr 2

/-- **The drain's end, a new chunk**: `malloc` of a chunk, to `mretCut`, or a stop entry in it. -/
theorem drained_mret (hU : Under ρ k r.ctx) (P : r.Loc) (hTr : r.T = keccakT) (hb8 : r.c.rt.budget ≤ r.c.S)
    {st1 : MachineState} (hA : r.At k (drainedCut keccakT) r.qDrained g st)
    (hm : Match ((drainedCut keccakT).envAt k g st.data) wDrained.S1 st1.data)
    (hc : CondsOk ((drainedCut keccakT).envAt k g st.data) [(chunkNC, false)])
    (hpc : Stop.Ok ((drainedCut keccakT).envAt k g st.data) k st1 (.call "malloc" keccakT.mret)) :
    Eventually ρ.tr (fun st2 ↦
      r.At k (mretCut keccakT) r.qMret
        (gC [] [(.rax, 48)] [] ((drainedCut keccakT).envAt k g st.data) st2.data) st2 ∨
        ρ.Stp st2) st1 := by
  obtain ⟨hg, hdf, -, h45⟩ := hA.p
  set E := (drainedCut keccakT).envAt k g st.data with hE
  have hrs : (drainedCut keccakT).rs = rs0 ++ [] := rfl
  have hchk := ok_new
  simp only [newKChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, ⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hborn⟩, hrdi⟩, hrsp1⟩, -⟩ := hchk
  have hz : chunkC.eval E = true := by
    have h1 : (!chunkC.eval E) = false := hc.1
    simpa using h1
  rw [chunkC_eval (x := r.nR) (by rw [show E.vars 45 = g 45 from rfl, h45, r.rowsD])] at hz
  have hmod : r.nR % chunkRows = 0 := of_decide_eq_true hz
  have hk1 := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  obtain ⟨σ1, h1, tb1, hS1⟩ := drained_seg P hA hm hk1 limDrK0_ok hso1 mem_drained.2.1
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    rw [leaf_rsp hrs hg hm hrsp1]; exact BitVec.add_zero _
  let m1 : MachineData := { st1.data with regs := st1.data.regs.set64 .rsp r.c.R }
  let b : PB := ⟨σ1, h1, tb1, m1⟩
  have hb : r.BaseOk b :=
    ⟨⟨hS1.own, SegStep.congr' hS1.step rfl, hS1.kept⟩,
      show (st1.data.regs.set64 .rsp r.c.R).get64 .rsp = _ from get64_set64_self _ _ _,
      hm.df.trans hdf, fun s hs i hi ↦ staged P hTr hA (d := st1.data) hm mem_staged.2 s hs i hi⟩
  have H0 : r.Push b σ1 r.ob st1.data := (Push.init P hb).congr rfl
  obtain ⟨RA, -⟩ := hb.rows P
  have hTa : RowTableAl st1.data.dmem r.tA r.xT := RA.tables r.t r.Tok.ht
  have hrdi1 : (reg st1.data .rdi).toNat = r.cb := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi, cb5 hTr]
    rfl
  have hrt : r.c.rt = ρ.rt := hU.hin.rt
  have hFn := hU.ok.malloc r.c.S (hrt ▸ hb8) σ1
  rw [← hrt] at hFn
  have hspec := specOrStop_of hFn
  have hRP := H0.rtPre P hb hr1
  refine callRt P (by rw [hrs]; rfl) hA hm hpc rfl hcall hspec
    ⟨⟨hRP, by rw [hrdi1]; exact r.cb_pos, .of_push P.align hr1 (hm.df.trans hdf)⟩, hU.hin.onStk hr1⟩ (fun m2 hq ↦ ?_) (by simpa using hcov)
    hborn (by decide) rfl
    fun st2 hq ↦ ⟨fresh2_none (by simp [mretCut, mkCut, rs0]),
      fun q hq ↦ by simp [mretCut, mkCut] at hq, hmod,
      fun h0 ↦ let ⟨⟨_, hal⟩, _⟩ := hq; ProverAsm.Runtime.cause_of_null hal.2.1 h0, fun hp0 ↦ ?_⟩
  · obtain ⟨⟨σ', hal⟩, hdf2⟩ := hq
    refine ⟨hdf2, ⟨hal.1.1.1, hU.hin.kept hU.full hRP hal.1⟩, fun a ha ↦ ?_⟩
    rcases Push.chg hb H0 hr1 hal.1 (X := fun _ ↦ False) (fun _ h ↦ h.elim) ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  · obtain ⟨⟨σ', hal⟩, -⟩ := hq
    have h48 : gC [] [(.rax, 48)] [] E st2.data 48 = reg st2.data .rax := by simp [gC]
    rw [h48] at hp0 ⊢
    rcases hal.2.1 with ⟨h0, -⟩ | ⟨-, hd, hal8, hl⟩
    · exact absurd h0 hp0
    rw [hrdi1] at hd hl
    refine ⟨b, σ', hb, Push.malloc P hb H0 hr1 hal.1 (hU.hin.kept hU.full hRP hal.1) hd hl r.cb_pos hal.2.2, ?_,
      hal8 3 (by decide) (by rw [hrdi1]; exact Nat.le_trans (by decide) (Nat.le_mul_of_pos_right chunkRows (rowBytes_bounds r.t).1))⟩
    refine rowTableAt_agree (t := r.t) hTa fun p hp ↦ hal.1.2.2.2.1 p fun hc ↦ ?_
    obtain ⟨n1, n2, n3⟩ := H0.stable P hb hr1 hp
    rcases hc with h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact h
    · exact not_isNone_of_isSome n3 h

/-- **A null chunk**: the allocation failure, a stop entry. -/
theorem mret_stop (hU : Under ρ k r.ctx)
    {st' : MachineState} (hA : r.At k (mretCut keccakT) r.qMret g st)
    (hm : Match ((mretCut keccakT).envAt k g st.data) wMret.S0 st'.data)
    (hc : CondsOk ((mretCut keccakT).envAt k g st.data) [(nullC, true)])
    (hpc : st'.pc = Host.addrOf (k + 10706)) :
    Eventually ρ.tr ρ.Stp st' := by
  obtain ⟨hg, -, -, hnull, -⟩ := hA.p
  have hrs : (mretCut keccakT).rs = rs0 ++ [] := rfl
  obtain ⟨h0, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  obtain ⟨d', pc'⟩ := st'
  simp only at hpc hm
  subst hpc
  exact RC.stop_at hU.hin hA h0 hm mem_drained.2.2.2.1 fun m h1 h2 h3 ↦ Placed.Cells.stop_alloc hU.ok hU.code allocErrK_walk h1 h2 h3 (hnull (nullC_true hc.1))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
