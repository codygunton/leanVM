module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.Run
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `row(4)`: the row's end

At the row's end (5153, `endCut`) the kit's `qEnd` gives `Tail` at `s.row 4`:

- `end_dirty`: the end's dirty frame bytes are the callee's return slot, `48`, `96`, the error's
  `192..296` and table `4`'s 32 bytes, all `fw`'s: every other frame byte, and so every word
  `Tail` keeps, is the row's entry's (`end_keep`, `end_word`);
- the machine on its segment after the row (`SegOn.of_opStep`, `FrameOk.of_opStep` from the
  handler's entry, the read-only data outside the rows' blocks given), and the rows' blocks apart
  from it (`end_rowsOffR`: the old ones by the drain's end's `RowsOff`, the new ones handed out);
- `row_spec`: `RowSpec`'s statement with the read-only data outside the rows' blocks.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.Arith (frame_range frame_in RowsOff)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

/-! ## The machine's regions -/

/-- **A region of the machine** is not wrapping, not empty and data memory. -/
theorem SegHeld.region [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb) {z : Region}
    (hz : z ∈ segRegions sa ga pgt n pg h gh s.mem.g) :
    NoWrap z.1 z.2 ∧ 0 < z.2 ∧ Mapped d z.1 z.2 := by
  refine ⟨H.disj.1 z hz, ?_⟩
  have hz' := hz
  simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hz'
  rcases hz' with rfl | rfl | rfl | (hp | hb) | hg
  · exact ⟨by show 0 < segBytes; decide, H.mapped _ List.mem_cons_self⟩
  · exact ⟨by show 0 < gpowBytes; decide, H.mapped _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact ⟨by have := H.pagesPos; dsimp only; omega,
      H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · refine ⟨?_, H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hp)))⟩
    simp only [pageRegs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, -, rfl⟩ := hp
    show 0 < cellBytes * pageCells
    decide
  · exact ⟨H.pos z hb, (H.live z hb).2.1⟩
  · exact ⟨GPowAt.blocks_pos H.gpow H.inv hg, (H.gLive z hg).2.1⟩

variable [Host] {k : Nat} {c : OpCtx}

/-! ## The frame at the row's end -/

/-- **A dirty frame byte at the row's end**: the callee's return slot, `48`, `96`, the error's
`192..296` or table `4`'s 32 bytes. -/
theorem end_dirty {r : RC} (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim ((endCut jumpT).envAt k g d) (endCut jumpT).dirty p) :
    (r.c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < r.c.R.toNat) ∨
      (r.c.R.toNat + 48 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 56) ∨
      (r.c.R.toNat + 96 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 104) ∨
      (r.c.R.toNat + 192 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 296) ∨
      (r.c.R.toNat + 1280 ≤ p.toNat ∧ p.toNat < r.c.R.toNat + 1312) := by
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) (B := endCut jumpT) (more := []) rfl hg (d := d)
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P.toLoc
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  have hq' : q ∈ [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272),
      (0, 1288, 1320)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb hlo hhi
  all_goals try (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; rw [e8] at hlo hhi; omega)
  rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
  exact absurd ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
    (not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf)

/-- **A frame byte off the end's dirty ranges** holds the row's entry's. -/
theorem end_keep {r : RC} (P : r.Pre) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k (endCut jumpT) Q g st) {p : BitVec 64}
    (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hn : ¬ InLim ((endCut jumpT).envAt k g st.data) (endCut jumpT).dirty p) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  have hO : ¬ r.O p := by
    have := RC.out_frame P.toLoc (p - (r.c.R - 8#64)).toNat hf
    rwa [base_off] at this
  have hU : ¬ Unm r.m p := not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
  exact hA.frame p fun h ↦ by
    rcases h with h | (h | h) | h | h
    · exact hn h
    · exact hO h
    · exact hU h
    · exact hO h
    · exact hU h

/-- **A dirty frame byte at the row's end is `fw`'s.** -/
theorem end_fw {r : RC} (hc : r.c = c) (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim ((endCut jumpT).envAt k g d) (endCut jumpT).dirty p) : fw c p := by
  subst hc
  have HF := P.op.toHFrame
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P.toLoc
  have fwr : ∀ {o n : Nat}, (o, n) ∈ [(24, 8), (32, 8), (48, 8), (64, 8), (96, 8), (112, 8),
      (124, 4), (144, 4), (160, 8), (192, errBytes), (528, 32), (rowsOff 4, 32),
      (2456, 3 * faultBytes)] → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  rcases end_dirty P hg hf hp with h | h | h | h | h
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact fwr (o := 48) (n := 8) (by simp) (by decide) (by decide) h.1 h.2
  · exact fwr (o := 96) (n := 8) (by simp) (by decide) (by decide) h.1 h.2
  · exact fwr (o := 192) (n := errBytes) (by simp) (by decide) (by decide) h.1
      (by unfold errBytes; omega)
  · exact fwr (o := rowsOff 4) (n := 32) (by simp) (by decide) (by decide) h.1 h.2

/-- **A frame word off the end's dirty ranges** is the row's entry's. -/
theorem end_word {r : RC} (P : r.Pre) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k (endCut jumpT) Q g st)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    (hsep : ∀ j, o ≤ j → j < o + n → j < 48 ∨ (56 ≤ j ∧ j < 96) ∨ (104 ≤ j ∧ j < 192) ∨
      (296 ≤ j ∧ j < 1280) ∨ 1312 ≤ j)
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have HF := P.op.toHFrame
    have hp := inRange_off0 (b := r.c.R + BitVec.ofNat 64 o) hi
    refine end_keep P hA ((frame_range HF hn hon).2.2 _ hp) fun hd ↦ ?_
    have hb := frame_in HF hn hon hp
    have := hsep ((r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat - r.c.R.toNat)
      (by omega) (by omega)
    rcases end_dirty P hA.p.1 ((frame_range HF hn hon).2.2 _ hp) hd with h | h | h | h | h <;>
      omega

/-! ## The rows apart from the machine -/

/-- **The rows' blocks after the push apart from the machine**: the old ones by the drain's end's
`RowsOff`, the new ones handed out of the runtime's memory, unmapped memory or table `4`'s old
blocks. -/
theorem end_rowsOffR {r : DC} (P : r.Pre) {b : PB} (hb : r.BaseOk b) {σc : RtState}
    {x : RowTable} {d : MachineData} (H : r.Push b σc (x.blocks r.t) d) :
    RowsOffR r.c (Function.update r.c.rs r.t x) b.h1 r.sR b.tb1 := by
  obtain ⟨-, RO⟩ := hb.rows P
  have O := hb.on P
  have HB := O.held
  have hg : r.sR.mem.g = r.sZ.mem.g := by rw [r.sR_sZ]
  have hnwO : ∀ q ∈ r.ob, NoWrap q.1 q.2 := fun q hq ↦ (P.rows.live q (DC.mem_ob hq)).2.2
  -- A block of the rows after: an old one, or one handed out.
  have cls : ∀ y ∈ rowBlocks (Function.update r.c.rs r.t x), y ∈ rowBlocks r.c.rs ∨
      (Handed (r.c.S + 8) b.σ1 σc (InRegions r.ob) b.m1 d y.1 y.2 ∧ 0 < y.2) := by
    intro y hy
    rcases DC.mem_rb'.1 hy with h | h
    · exact .inl (DC.oth_rows h)
    · rcases H.handed y h with h' | hd
      · exact .inl (DC.mem_ob h')
      · exact .inr ⟨hd, H.pos y h⟩
  -- A handed block is apart from a solid region.
  have fresh : ∀ {y z : Region}, Handed (r.c.S + 8) b.σ1 σc (InRegions r.ob) b.m1 d y.1 y.2 →
      0 < y.2 → Solid b.σ1 b.m1.dmem r.ob z → Apart y.1 y.2 z.1 z.2 := fun hd hyp hz ↦
    apart_symm (hz.apart_fresh hnwO hd.2.1 hyp fun p hp ↦ (handed_byte hd hp).1)
  refine ⟨fun y hy z hz ↦ ?_, fun y hy e he ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hg] at hz
    rcases cls y hy with h | ⟨hd, hyp⟩
    · exact RO.seg y h z hz
    · obtain ⟨hnw, hpos, hm⟩ := SegHeld.region HB hz
      exact fresh hd hyp ⟨hnw, hpos, fun p hp ↦ ⟨HB.notOwned p ⟨z, hz, hp⟩, mapped_byte hm hp⟩,
        fun q hq ↦ apart_symm (RO.seg q (DC.mem_ob hq) z hz)⟩
  · rcases cls y hy with h | ⟨hd, hyp⟩
    · exact RO.empty y h e he
    · obtain ⟨hnw, hm, hno, -⟩ := HB.empty e he
      exact fresh hd hyp ⟨hnw, Nat.succ_pos _, fun p hp ↦
        ⟨hno p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte hm hp⟩,
        fun q hq ↦ apart_symm (RO.empty q (DC.mem_ob hq) e he)⟩
  · rcases cls y hy with h | ⟨hd, hyp⟩
    · exact RO.table y h
    · have hT := HB.table
      refine ⟨fresh hd hyp ⟨hT.2.1, by show 0 < tableBytes; decide, fun p hp ↦
          ⟨hT.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte hT.1 hp⟩,
          fun q hq ↦ apart_symm (RO.table q (DC.mem_ob hq)).1⟩, fun tb htb q hq ↦ ?_⟩
      have hT' := HB.table
      rw [htb] at hT'
      obtain ⟨hql, hqm, hqnw⟩ := hT'.2.2.2.2.2.2.2.1 q hq
      exact fresh hd hyp ⟨hqnw, tableBlocks_pos hT'.2.2.2.2.2.1 q hq,
        fun p hp ↦ ⟨not_own_of_live O.rt.2.2.1 hql hp, mapped_byte hqm hp⟩,
        fun q' hq' ↦ apart_symm ((RO.table q' (DC.mem_ob hq')).2 tb htb q hq)⟩
  · rcases cls y hy with h | ⟨hd, hyp⟩
    · exact RO.stack y h
    · have := apart_stack_of_bytes O.rt.1 hd.2.1 hyp fun p hp ↦ (handed_byte hd hp).2.2
      have e : rspOf b.m1 - BitVec.ofNat 64 (r.c.S + 8) = r.c.R - 8#64 - BitVec.ofNat 64 r.c.S := by
        rw [hb.rsp, BitVec.ofNat_add]; ring
      rwa [e, show r.c.S + 8 + 8 = r.c.S + 16 by omega] at this

/-! ## The row's end -/

/-- **The handler's writes are no read-only data.** -/
theorem W_ro (H : OpPre c) {p : BitVec 64} (hW : c.W p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  rcases hW with hs | hf
  · obtain ⟨x, hx, -, hca, -⟩ := H.on.ro hro
    exact not_inRange_of_apart' hca.1 (stack_noWrap H.on.rt.1) hca.2.1 hx hs
  · have F := H.frame
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (H.on.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact not_inRange_of_apart' H.on.consts.2.2.1 hnwF F.frob hin hf
      · exact not_inRange_of_apart' H.on.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact not_inRange_of_apart' H.on.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (H.on.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (H.on.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (H.on.pool_solid (List.mem_append_right _ hx)).1 hnwF
        (F.segConsts x hx) hin hf

omit [Host] in
/-- EBP at the row's end: the pc. -/
theorem pc_eval {pc : Nat} (h : pc < 2 ^ 32) :
    (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 pc)).toNat % 2 ^ 32 = pc := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 pc) 0 4 = BitVec.ofNat 64 pc := by
    unfold Sym.bytesOf
    rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show pc < 2 ^ (8 * 4) by omega)]
  simp only [UnOp.apply, hb, BitVec.toNat_ofNat]
  omega

variable {cv d f : K} {s : SegMem GPow} {m : MachineData}

/-- **The row's fields from the row's entry**: the pc, `fp`, the three counts, the bytecode count,
each in the frame there. -/
theorem row_src (H : OpPre c) (hcn : c.cnt < 2 ^ 32) (M : RowPre c cv d f s m) :
    (dc M.toMid.rc).Src (rowFs c) :=
  have P : (dc M.toMid.rc).Pre := M.toMid.pre H
  DC.drow_src (r := dc M.toMid.rc) (os := [64, 112, 144]) (n := 4) rfl (.inl rfl) rfl
    (word4_lt H.opLocals.pc32) (show offDirty jumpT 124 4 = true by decide)
    (show offDirty jumpT 816 8 = true by decide) M.fpW
    (P.toLoc.keepWord (o := 816) rfl H.opLocals.cnt) hcn fun i hi ↦ by
      match i, hi with
      | 0, _ => exact ⟨⟨by decide, (show offDirty jumpT 64 4 = true by decide)⟩, M.k0W,
        FrameAddress.wordAt_lt M.k0W⟩
      | 1, _ => exact ⟨⟨by decide, (show offDirty jumpT 112 4 = true by decide)⟩, M.k1W,
        FrameAddress.wordAt_lt M.k1W⟩
      | 2, _ => exact ⟨⟨by decide, (show offDirty jumpT 144 4 = true by decide)⟩, M.k2W,
        FrameAddress.wordAt_lt M.k2W⟩

/-- **`Tail` at the row's end**, the read-only data outside the rows' blocks. -/
theorem tail_of_end (H : OpPre c) (hcn : c.cnt < 2 ^ 32) (hR : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p)
    (M : RowPre c cv d f s m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : (dc M.toMid.rc).At k (endCut jumpT) (dc M.toMid.rc).qEnd g st) :
    Tail c cv d f (s.row 4) st.data := by
  set D := dc M.toMid.rc
  have P : D.Pre := M.toMid.pre H
  obtain ⟨hg, hdf, b, σc, x, hb, HP, hT, hcnt, hpost⟩ := hA.p
  have hnew : RowNew c.m0.dmem st.data.dmem c.rs (Function.update c.rs 4 x) 4 (rowFs c) :=
    (HP.rowNew P hb hcnt hpost (row_src H hcn M)).from_entry H.rows.tables P.rowByte
  obtain ⟨RA, OS⟩ := HP.finish P hb hT hcnt
  have e : D.sR = s.row 4 := D.sR_eq
  have RO := end_rowsOffR P hb HP
  rw [e] at RA OS RO
  have hrsp : rspOf st.data = c.R := RC.rsp_at (k := k) (A := endCut jumpT) (more := []) rfl rfl hA
  have keepM : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = m.dmem.get? p := fun p hf hn ↦
    end_keep (p := p) P hA hf fun hd ↦ hn (end_fw rfl P hg hf hd)
  have word : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 →
      (∀ j, o ≤ j → j < o + n → j < 48 ∨ (56 ≤ j ∧ j < 96) ∨ (104 ≤ j ∧ j < 192) ∨
        (296 ≤ j ∧ j < 1280) ∨ 1312 ≤ j) →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun hn hon hsep hw ↦ end_word P hA hn hon hsep hw
  -- The machine on its segment, from the handler's entry.
  have hrbS : ∀ p, InRegions (rowBlocks c.rs) p → ¬ scratchRet c.m0 (c.S + 8) p := by
    rintro p ⟨y, hy, hpy⟩ hs
    have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
      rw [H.rsp, BitVec.ofNat_add]; ring
    have hap : Apart y.1 y.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
      rw [e, show c.S + 8 + 8 = c.S + 16 by omega]; exact H.rowsStack y hy
    exact not_inRange_of_apart' (H.rows.live y hy).2.2 (stack_noWrap H.on.rt.1) hap hpy hs
  have hOn := H.on.of_opStep OS (hrsp.trans H.rsp.symm) hdf (fun _ h ↦ W_ro H h) hR hrbS
  obtain ⟨hF, hlk⟩ := FrameOk.of_opStep H.on H.frame H.lookupsOff OS hR
    fun p hp ⟨y, hy, hpy⟩ ↦ not_inRange_of_apart' (H.rows.live y hy).2.2 H.frame.noWrap
      (H.rows.frame y hy) hpy hp
  have hseg : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have h := M.segW
    rw [e] at h ⊢
    exact word (by decide) (by decide) (fun j _ _ ↦ by omega) h
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hf hn ↦ (keepM p hf hn).trans (M.keep p hf hn)
    r15 := ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans M.r15
    step := ⟨σc, b.h1, b.tb1, Function.update c.rs 4 x, OS, RA, hOn, hF, hlk,
      RO, hnew⟩
    entry := M.entry
    own := by
      rw [← e, D.sR_sZ]
      exact hb.seg.own.trans M.own
    align := M.align
    segW := hseg
    progW := word (o := 88) (by decide) (by decide) (fun j _ _ ↦ by omega) M.progW
    cacheW := word (o := 496) (by decide) (by decide) (fun j _ _ ↦ by omega) M.cacheW
    fpW := word (o := 124) (by decide) (by decide) (fun j _ _ ↦ by omega) M.fpW
    rbp := by
      show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
      rw [hA.m.regs .rbp _ rfl]
      show (UnOp.apply (.bytes 0 4) .W64 (g 33)).toNat % 2 ^ 32 = _
      rw [hg.pc]
      exact pc_eval (word4_lt H.opLocals.pc32)
    cW := word (o := 24) (by decide) (by decide) (fun j _ _ ↦ by omega) M.cW
    dW := word (o := 160) (by decide) (by decide) (fun j _ _ ↦ by omega) M.dW
    fW := word (o := 32) (by decide) (by decide) (fun j _ _ ↦ by omega) M.fW }

/-- **`row`'s contract** (`RowSpec`), the read-only data outside the rows' blocks: from 4868
under `RowPre`, 5153 with `row(4)` done and the row pushed (`Tail`), or a stop entry. -/
theorem row_spec {E : RunCfg} (hp : Placed code k) (hE : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hC : RowKit.Callees E jumpT c.rt c.S) (H : OpPre c)
    (hr : SegMem.SameRanges c.s s) (hroom : Room E s 1 1)
    (hR : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p) (hrl : s.seg.rows 4 < 2 ^ 32)
    (hcn : c.cnt < 2 ^ 32)
    (M : RowPre c cv d f s m) :
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 5153) ∧ Tail c cv d f (s.row 4) st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 4868)⟩ :=
  (row_end (r := M.toMid.rc) hp hE hF hC (hI.of_segStep H.toPieceCore M.toMid.step.choose_spec.choose_spec.choose_spec.1 hr hroom) rfl
    (M.toMid.pre H) hrl).monoR fun st h ↦ by
    rcases h with ⟨g, hA⟩ | h
    · exact .inl ⟨hA.pc, tail_of_end H hcn hR M hA⟩
    · exact .inr h

end

#guard_axioms tail_of_end
#guard_axioms row_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump.Row
