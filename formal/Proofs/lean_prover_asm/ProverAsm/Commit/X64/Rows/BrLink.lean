module

import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverAsm.Commit.X64.Rows.Link
public import ProverAsm.Commit.X64.Rows.DeepWords
public import ProverX64V3Clmul.Ntt.RowsDisp.Br1

/-!
# `rows` of a codeword kept before its deep layers: the job's premises, and the whole arm

- `NewBlocks`: what a block that the code allocated gives a dispatch: its bytes are off all that the dispatch may write.
- `rs_ok`: each region of the job's words and tables is one that the claims may read.
- `br1_done`: from 1386, the dispatch, to `JobDone` or a stop.
- `rows_before`: `rows` of such a codeword, from the entry to the return or a stop.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort ReserveStopFor)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.Ntt.RowsDisp (Call br1Site Far OutOk OutRo ArgOk BrJob Br1Pre Br1At)

set_option Elab.async false

@[expose] public section

/-- Two parts of the runs do not meet, and the earlier one ends first. -/
theorem RunsTo.before {ps : List Nat} {ls i : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls i parts) :
    (∀ p ∈ parts, p.1 + p.2 ≤ i) ∧ parts.Pairwise fun a b => a.1 + a.2 ≤ b.1 := by
  induction h with
  | nil => exact ⟨fun p hp => (by cases hp), List.Pairwise.nil⟩
  | snoc _ hr ih =>
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨ih.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp | hp
      · have := ih.1 p hp; omega
      · rw [List.mem_singleton.mp hp]
    · rw [List.mem_singleton.mp hb]; exact ih.1 a ha

/-- A range in a range that does not wrap around. -/
theorem sub_range {a : BitVec 64} {M o c : Nat} (hnw : NoWrap a M) (ho : o + c ≤ M) (hc : 0 < c) :
    NoWrap (off a o) c ∧ (off a o).toNat = a.toNat + o ∧ ∀ q, InRange (off a o) c q → InRange a M q := by
  have hM : a.toNat + M ≤ 2 ^ 64 := hnw
  have e : (off a o).toNat = a.toNat + o := Sym.toNat_add_ofNat a o (by omega)
  refine ⟨by unfold NoWrap; omega, e, fun q hq => ?_⟩
  obtain ⟨j, hj, rfl⟩ := InRange.exists hq
  rw [off, addr_add]
  exact inRange_ofNat (by omega) (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep n : Nat} {σ0 σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {xs : List K}
  {w ev tb : BitVec 64} {m0 : MachineData} {cap : Nat} {parts : List (Nat × Nat)} {g : Nat → BitVec 64}
  {st1 st : MachineState}

/-- **The facts at 1386**: the cut, its live blocks, and the record since the entry. -/
structure AtJob (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (N start deep n : Nat) (lane : Nat → Array K) (msg : List K) (ps : List Nat) (xs : List K) (w : BitVec 64)
    (m0 : MachineData) (cap : Nat) (parts : List (Nat × Nat)) (g : Nat → BitVec 64) (st1 : MachineState)
    (σ : RtState) : Prop where
  pre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0
  more : RowsMore S σ0 T pool wp sc N n ps m0
  bef : Before rt S σ0 N start deep n lane ps xs w m0
  stack : 608 ≤ S
  cut : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dq (AtDn rt σ0 m0 N deep n ps cap parts) g st1 (rtRel σ0.own)
  live : σ.live = [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] ++ σ0.live
  since : Since rt S σ0 T pool wp cell sc m0 σ sc.lines [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)]
    (InRange (reg m0 .rdi) 24) { m0 with dmem := st1.data.dmem }

namespace AtJob
variable (h : AtJob k rt S σ0 T pool wp cell sc N start deep n lane msg ps xs w m0 cap parts g st1 σ)
include h

/-- **A byte of one of the three blocks**: data memory at 1386, off all that a dispatch may write. -/
theorem block {b : BitVec 64 × Nat} (hb : b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)]) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) :
    RtMem σ0 T sc.lines m0.dmem q ∧ (st1.data.dmem.get? q).isSome ∧ ¬σ.own q ∧ GotApart q 1 ∧ ¬scratchRet m0 S q ∧
      ¬InRegions (sc.regions T) q ∧
      ¬(DispatchReads pool wp T cell st1.data.dmem q ∨ WorkerMem σ wp T sc.tbs st1.data.dmem q) ∧
      (2 ≤ T → ¬ThreadRo q) := by
  have hla := h.since.disp.1.2.1
  have hP := h.pre.2.2.2.1
  have hbl : b ∈ σ.live := by rw [h.live]; exact List.mem_append_left _ hb
  obtain ⟨hmap, hnw, -⟩ := hla.2.2 b hbl
  obtain ⟨i, hi, he⟩ := InRange.exists hq
  have hnew := h.cut.p.1.arm.blks.new hb hi
  rw [← he] at hnew
  have hrt : RtMem σ0 T sc.lines m0.dmem q := hnew.imp id .inl
  refine ⟨hrt, by rw [he]; exact hmap i hi, by rw [he]; exact hla.1 b hbl i hi, fun l hl j hj hx => ?_, fun hx => ?_,
    fun ⟨r, hr, hx⟩ => ?_, fun hx => ?_, fun hT hx => ?_⟩
  · refine h.since.disp.1.2.2.2.1 b hbl l hl j hj ?_
    rw [BarFix.one hx]
    exact hq
  · obtain ⟨hm, ho⟩ := stack_ok (h.bef.ctx h.stack) hx
    exact hnew.elim ho (not_none_of_some hm)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (tls_safe h.pre h.more hi (.inl hx)).rt hrt
    · rw [List.mem_singleton.mp hr] at hx
      have hjl : lineBlock (sc.lines i) ∈ σ0.live := (hP.1.2.2.2.1 i hi).2.1 (by
        unfold InRange lineBlock lineBytes at hx
        omega)
      refine live_not_both hla hbl (by rw [h.live]; exact List.mem_append_right _ hjl) (fun hbe => ?_) hq hx
      have hbm := h.pre.2.2.1.2.2.1.2.2 _ hjl
      rw [← hbe] at hbm
      exact (h.cut.p.1.arm.blks.new hb hbm.2.2.2.2.1).elim (h.pre.2.2.1.2.2.1.1 _ (hbe ▸ hjl) 0 hbm.2.2.2.2.1)
        (not_none_of_some (hbm.1 0 hbm.2.2.2.2.1))
  · have hr := h.since.back_reads hx
    exact (shared_safe h.pre hr (reads_mapped h.pre hr)).rt hrt
  · obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := h.pre
    obtain ⟨-, hb, -, he, -⟩ := hsh.2.2.2.2.1 hT q hx
    exact not_rtMem ((hsh.2.2.2.2.2 hT).1 q (.inr hx)) hb he hrt

/-- The call of the dispatch. -/
abbrev call (_ : AtJob k rt S σ0 T pool wp cell sc N start deep n lane msg ps xs w m0 cap parts g st1 σ) : Call :=
  siteCall rt S σ T pool wp cell sc sc.lines parts.length m0 st1.data.dmem

/-- The job. -/
abbrev job (_ : AtJob k rt S σ0 T pool wp cell sc N start deep n lane msg ps xs w m0 cap parts g st1 σ)
    (ev tb : BitVec 64) : BrArgs := deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts

omit [Host] h in
theorem outB_mem : outB n ps.length g ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- The output is in its block. -/
theorem out_in {q : BitVec 64} (hq : (h.job ev tb).Out q) : InRange (g 40) (8 * (n * ps.length)) q :=
  deepJob_out_in h.bef.n0 h.cut.p.1.runs (by have := h.bef.size; omega) hq

theorem outOk : OutOk h.call (h.job ev tb).Out where
  own := fun _ hq => (h.block outB_mem (h.out_in hq)).2.2.1
  stack := fun _ hq => (h.block outB_mem (h.out_in hq)).2.2.2.2.1
  scr := fun _ hq => (h.block outB_mem (h.out_in hq)).2.2.2.2.2.1
  pool := fun _ hq => (h.block outB_mem (h.out_in hq)).2.2.2.2.2.2.1
  task := fun _ hq he => h.more.inTask.not_rt (by
    have h1 := (h.block outB_mem (h.out_in hq)).1
    rw [he] at h1
    exact h1)
  some := fun _ hq => (h.block outB_mem (h.out_in hq)).2.1

theorem outRo : OutRo h.call br1Site (h.job ev tb).Out where
  got := fun _ hq => (h.block outB_mem (h.out_in hq)).2.2.2.1
  ro := fun hT _ hq => (h.block outB_mem (h.out_in hq)).2.2.2.2.2.2.2 hT
  vt := fun q hq hx => (h.more.ro (addrOf builtRowsAVtableLabel + BitVec.ofNat 64 vtableCall, 8)
    (List.mem_append_right _ List.mem_cons_self) q hx).1.not_rt (h.block outB_mem (h.out_in hq)).1

/-- **A byte off all that a dispatch may write, which is not `IN_TASK`'s**, is one that the claims may read. -/
theorem far {q : BitVec 64} (hb : RowsByte S σ0 T pool wp sc m0 q) (ht : q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel) :
    Far h.call (h.job ev tb).Out q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.since.byte h.pre hb
  exact ⟨h2, h4, h3, h5, h6, ht, fun hx => hb.not_rt (h.block outB_mem (h.out_in hx)).1, h1⟩

/-- A byte of the parts or of the places. -/
theorem far_block {b : BitVec 64 × Nat} (hb : b ∈ [partB cap g, (g 24, 8 * ps.length)]) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : Far h.call (h.job ev tb).Out q := by
  have hb' : b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)] := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h.block hb' hq
  refine ⟨h3, h5, h4, h6, h7, fun he => h.more.inTask.not_rt (by rw [he] at h1; exact h1), fun hx => ?_, h2⟩
  have hap := h.cut.p.1.arm.blks.apart
  have hla := h.since.disp.1.2.1
  have hnw : ∀ b ∈ [partB cap g, outB n ps.length g, (g 24, 8 * ps.length)], NoWrap b.1 b.2 := fun b hb =>
    (hla.2.2 b (by rw [h.live]; exact List.mem_append_left _ hb)).2.1
  have hx := h.out_in hx
  rcases List.mem_cons.mp hb with rfl | hb
  · exact not_both_of_apart ((List.pairwise_cons.mp hap).1 _ List.mem_cons_self) (hnw _ hb') (hnw _ outB_mem) hq hx
  · obtain rfl := List.mem_singleton.mp hb
    exact not_both_of_apart ((List.pairwise_cons.mp (List.pairwise_cons.mp hap).2).1 _ List.mem_cons_self)
      (hnw _ outB_mem) (hnw _ hb') hx hq

theorem pre' : ProverX64V3Clmul.Ntt.RowsDisp.Pre br1Site h.call := by
  refine h.since.pre h.pre h.more (fun _ hq => .inl hq) h.stack ?_ (List.mem_cons_self)
  have h1 := h.cut.p.1.runs.length_le
  have h2 := h.bef.cnt_lt
  omega

/-- **Each region of the job's words and tables is one that the claims may read.** -/
theorem rs_ok (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) (hsh : (h.job ev tb).Shape) :
    ∀ r ∈ (h.job ev tb).rs, NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → h.call.Reads br1Site (h.job ev tb).Out q := by
  have hC := h.bef.ctx h.stack
  have hfnw : NoWrap (rspOf m0 - BitVec.ofNat 64 608) 616 := h.pre'.fr_nw
  -- a word of the frame
  have fr : ∀ o c, 0 < c → 68 ≤ o → o + c ≤ 616 → NoWrap (off (rspOf m0 - BitVec.ofNat 64 608) o) c ∧
      ∀ q, InRange (off (rspOf m0 - BitVec.ofNat 64 608) o) c q → h.call.Reads br1Site (h.job ev tb).Out q :=
    fun o c hc h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := sub_range hfnw h2 hc
      refine ⟨e1, fun q hq => .inl ⟨e3 q hq, ?_, ?_, fun ⟨_, hx, _⟩ => (by cases hx)⟩⟩
      · rw [NativeRustcX64.Sym.inRange_iff e1, e2] at hq
        show (rspOf m0 - BitVec.ofNat 64 608).toNat + 16 ≤ _
        omega
      · rintro ⟨x, hx, hin⟩
        rw [NativeRustcX64.Sym.inRange_iff e1, e2] at hq
        have hx' : x.1 + x.2 ≤ 68 ∧ 0 < x.2 := by
          simp only [br1Site, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        obtain ⟨g1, g2, -⟩ := sub_range hfnw (o := x.1) (c := x.2) (by omega) hx'.2
        have hin : InRange (off (rspOf m0 - BitVec.ofNat 64 608) x.1) x.2 q := hin
        rw [NativeRustcX64.Sym.inRange_iff g1, g2] at hin
        omega
  -- a region of the arguments, or a table
  have hr8 : (reg m0 .r8).toNat = msg.length := by
    obtain ⟨-, -, -, -, ev, tb, -, -, hr8, -⟩ := h.pre
    exact hr8
  have hR : ∃ ts, ProverAsm.Statement.TablesAt m0 S ts ∧ ts = runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := h.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨_, ht, rfl, hR⟩
  obtain ⟨_, ht, rfl, hR⟩ := hR
  obtain ⟨hmN, hmT⟩ := table_mine hC hN ht hR
  have rgn : ∀ r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables).tail, (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) →
      NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Far h.call (h.job ev tb).Out q := fun r hr hm => by
    refine ⟨(hR.entry (List.mem_of_mem_tail hr)).1.1, fun q hq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    refine h.far (region_byte h.pre hN hr hq (hm i hi).1) fun he => h.more.itArgs ev tb hN ?_
    rw [hr8, ← he]
    exact ⟨r, List.mem_of_mem_tail hr, hq⟩
  have sub : ∀ {r : BitVec 64 × Nat}, (NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Far h.call (h.job ev tb).Out q) →
      ∀ o c, 0 < c → o + c ≤ r.2 → NoWrap (off r.1 o) c ∧
        ∀ q, InRange (off r.1 o) c q → h.call.Reads br1Site (h.job ev tb).Out q := fun {r} hr o c hc ho => by
    obtain ⟨e1, -, e3⟩ := sub_range hr.1 ho hc
    exact ⟨e1, fun q hq => .inr (hr.2 q (e3 q hq))⟩
  have obj : ∀ r ∈ (objs ps xs.length w m0).tail, NoWrap r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → Far h.call (h.job ev tb).Out q := fun r hr => by
    refine rgn r ?_ fun i hi => h.bef.mine h.stack (List.mem_of_mem_tail hr) hi
    have hbuf : CodewordBuf m0.dmem (reg m0 .rdx) = some (w, 8 * xs.length) := by
      unfold CodewordBuf
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h.bef.tag).2, ite_eq_right (by decide),
        (ProverAsm.Bus.X64.wordAt_of_usizeAt h.bef.cwPtr).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h.bef.cwLen).2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨rs, he, hrs⟩ := objs_regions (N := N) (ps := ps) (msgLen := msg.length) (ev := ev) (tb := tb) hbuf
    rw [he, List.cons_append, List.tail_cons]
    exact List.mem_append_left _ (hrs r hr)
  have hcw := obj (reg m0 .rdx, 72) (by simp [objs])
  have hr9 := obj (reg m0 .r9, 8 * ps.length) (by simp [objs])
  have hw := obj (w, 8 * xs.length) (by simp [objs])
  have hla := h.since.disp.1.2.1
  have blk : ∀ b ∈ [partB cap g, (g 24, 8 * ps.length)], NoWrap b.1 b.2 ∧
      ∀ q, InRange b.1 b.2 q → Far h.call (h.job ev tb).Out q := fun b hb =>
    ⟨(hla.2.2 b (by
      rw [h.live]
      refine List.mem_append_left _ ?_
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).2.1, fun q hq => h.far_block hb hq⟩
  have hpt := blk _ List.mem_cons_self
  have hpl := blk _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hruns := h.cut.p.1.runs
  have hR' := h.cut.p.1
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr 224 8 (by decide) (by decide) (by decide)
    · exact fr 112 16 (by decide) (by decide) (by decide)
    · exact fr 152 24 (by decide) (by decide) (by decide)
    · exact fr 96 8 (by decide) (by decide) (by decide)
    · exact fr 496 24 (by decide) (by decide) (by decide)
    · exact fr 144 1 (by decide) (by decide) (by decide)
    · exact fr 104 8 (by decide) (by decide) (by decide)
    · exact fr 376 40 (by decide) (by decide) (by decide)
    · exact fr 248 16 (by decide) (by decide) (by decide)
    · exact sub hcw 48 24 (by decide) (by show 72 ≤ 72; decide)
    · exact fr 352 8 (by decide) (by decide) (by decide)
    · exact fr 360 8 (by decide) (by decide) (by decide)
    · exact fr 240 8 (by decide) (by decide) (by decide)
    · exact fr 368 8 (by decide) (by decide) (by decide)
    · refine ⟨h.more.scratchIndex.2.1, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := h.more.ro (addrOf scratchTlsIndexLabel, 16)
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) q hq
      exact .inr (h.far h1 h2)
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · have hx : (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) ∧
          r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
            ProverAsm.Statement.tableRegions runLayersTables).tail := by
        rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨hmN r hr, List.mem_append_left _ (List.mem_append_right _ hr)⟩
        · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
          exact ⟨hmT t ht', List.mem_append_right _ hr⟩
      obtain ⟨h1, h2⟩ := rgn r hx.2 hx.1
      exact ⟨h1, fun q hq => .inr (h2 q hq)⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi : i < parts.length := List.mem_range.mp hi
      have := hR'.len
      exact sub hpt (48 * i) 48 (by decide) (by show _ ≤ 48 * cap; omega)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi : i < parts.length := List.mem_range.mp hi
    have hps := deepJob_part (m0 := m0) (N := N) (deep := deep) (n := n) (ps := ps) (xs := xs) (w := w) (ev := ev)
      (tb := tb) (out := g 40) (pl := g 24) (pt := g 41) hi
    have hm := hruns.mem _ (List.getElem_mem hi)
    have hle := hm.le
    have hpos := hm.pos
    have hT := hsh.task i hi
    have hlen : ((h.job ev tb).part i).live.length = parts[i].2 := by rw [hps]; simp [deepPart]
    have hword : 0 < (h.job ev tb).words := Nat.mul_pos h.bef.n0 (Nat.two_pow_pos _)
    have hsrc : (h.job ev tb).at_ i + (h.job ev tb).words ≤ xs.length := hT.src
    unfold BrArgs.taskRs at hr
    rw [hlen] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show ((h.job ev tb).part i).run = off (reg m0 .r9) (8 * parts[i].1) by rw [hps]; rfl]
      exact sub hr9 _ 8 (by decide) (by show _ ≤ 8 * ps.length; omega)
    · rw [show ((h.job ev tb).part i).lp = off (g 24) (8 * parts[i].1) by rw [hps]; rfl]
      exact sub hpl _ _ (by omega) (by show _ ≤ 8 * ps.length; omega)
    · exact sub hw _ _ (by omega) (by show _ ≤ 8 * xs.length; omega)

omit [Host] h in
/-- The stack argument is the frame's last word. -/
theorem arg_addr : off (rspOf m0 - BitVec.ofNat 64 608) 616 = off (rspOf m0) 8 := by
  unfold off
  generalize rspOf m0 = a
  bv_omega

theorem argOk : ArgOk h.call (h.job ev tb).Out := by
  have hA : h.call.fr 616 = off (rspOf m0) 8 := arg_addr
  have hb := fun q (hq : InRange (h.call.fr 616) 8 q) => h.more.argByte q (hA ▸ hq)
  have hs := fun q hq => h.since.byte h.pre (hb q hq)
  exact
    { nw := by rw [hA]; exact h.more.arg.1.1
      own := fun q hq => (hs q hq).2.1
      stack := fun q hq => (hs q hq).2.2.2.1
      scr := fun q hq => (hs q hq).2.2.2.2.1
      pool := fun q hq => (hs q hq).2.2.2.2.2
      out := fun q hq hx => (hb q hq).not_rt (h.block outB_mem (h.out_in hx)).1
      task := fun q hq he => h.more.itArg (by
        rw [he, hA] at hq
        exact hq)
      some := fun j hj => (hs _ (inRange_ofNat hj (by decide))).1 }

/-- **The words of the frame that the code reads back.** -/
theorem br1Pre : Br1Pre h.call st1.data := by
  have hreg0 : (dq.envAt k g st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := by
    show (dq.regions g)[0]? = _
    rw [← base17 h.cut]
    rfl
  have hcnt : 8 * ps.length < 2 ^ 64 := h.bef.cnt_lt
  refine ⟨?_, ?_, ?_⟩
  · show WordAt _ _ 8 (st1.data.regs.get64 .r15).toNat
    rw [h.cut.m.regs .r15 (.var 24) rfl]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (known_usize h.cut h.cut.m (o := 16) (v := .var 24) (by decide) hreg0
      (by decide) fun i _ => rfl)
  · show WordAt _ _ 8 (st1.data.regs.get64 .r13).toNat
    rw [h.cut.m.regs .r13 (.var 38) rfl]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (known_usize h.cut h.cut.m (o := 24) (v := .var 38) (by decide) hreg0
      (by decide) fun i _ => rfl)
  · have hv : reg st1.data .rbp = BitVec.ofNat 64 ps.length :=
      (h.cut.m.regs .rbp (.var 55) rfl).trans h.cut.p.2.1
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 616) 8 _
    rw [arg_addr]
    exact h.bef.cnt.of_agree fun j hj => h.since.keeps h.pre (fun _ hq => .inl hq)
      (h.more.argByte _ (inRange_ofNat hj (by decide)))

omit h in
/-- The words of the codeword are not at address 0. -/
theorem words_ne (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hW : Before rt S σ0 N start deep n lane ps xs w m0) : w ≠ 0 := by
  obtain ⟨-, -, -, -, ev, tb, -, ⟨-, -, -, d', maxG, -, -, -, -, harm⟩, -⟩ := hpre
  have hw1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hW.tag).2
  rcases harm with ⟨h0, -⟩ | ⟨-, w', xs', hv, -⟩ | ⟨h0, -⟩
  · exact absurd (hw1.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)
  · obtain ⟨⟨c, -, h8, -, -, -, hne, -⟩, -⟩ := hv
    have h8' : UsizeAt m0.dmem (off (reg m0 .rdx) 56) w'.toNat := by
      have := h8
      rw [off, off, addr_add] at this
      exact this
    have he := (ProverAsm.Bus.X64.word_of_usizeAt hW.cwPtr).symm.trans (ProverAsm.Bus.X64.word_of_usizeAt h8')
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at he
    rw [he]
    exact hne
  · exact absurd (hw1.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2) (by decide)

/-- **The job's shape.** -/
theorem shape : (h.job ev tb).Shape := by
  have hla := h.since.disp.1.2.1
  have hR := h.cut.p.1
  have hsort : ps.Pairwise (· ≤ ·) := by
    obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, hs, -⟩ := h.pre
    exact hs
  have hP := hla.2.2 (partB cap g) (by rw [h.live]; exact List.mem_append_left _ List.mem_cons_self)
  have hL := hla.2.2 (g 24, 8 * ps.length) (by
    rw [h.live]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h1 : 48 * cap < 2 ^ 56 := hP.2.2.2.1
  have h2 := hR.len
  exact deepJob_shape h.bef hsort hR.runs (words_ne h.pre h.bef) hL.2.2.1 hL.2.1 (by omega)

/-- **The job at the site.** -/
theorem brJob {kb ka kf kr N0 : Nat} (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hkb : NativeRustcX64.Placed (ProverX64V3Clmul.Ntt.BuiltRows.Arm.stage).code kb)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hlay : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0)
    (hent : Kraken.label! br1Site.tramp = Host.addrOf (kb + 0)) :
    BrJob br1Site h.call (h.job ev tb) kb ka kf kr N0 := by
  have hsh := h.shape (ev := ev) (tb := tb)
  have hrs := h.rs_ok hN hsh
  have hR : ProverAsm.Statement.TablesAt m0 S runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := h.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨ht, hR⟩
  have hruns := h.cut.p.1.runs
  have hsz := h.bef.size
  have hla := h.since.disp.1.2.1
  have hO : NoWrap (g 40) (8 * (n * ps.length)) :=
    (hla.2.2 _ (by rw [h.live]; exact List.mem_append_left _ outB_mem)).2.1
  have hix := h.more.ro (addrOf scratchTlsIndexLabel, 16)
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have out : ∀ i (hi : i < parts.length), ∃ o c, ((h.job ev tb).part i).dst = off (g 40) o ∧
      (h.job ev tb).outLen i = c ∧ o = 8 * (n * parts[i].1) ∧ c = 8 * (n * parts[i].2) ∧ 0 < c ∧
      o + c ≤ 8 * (n * ps.length) := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := deepJob_out h.bef.n0 hruns hi (m0 := m0) (xs := xs) (w := w) (ev := ev) (tb := tb)
      (out := g 40) (pl := g 24) (pt := g 41)
    exact ⟨_, _, h1, h2, rfl, rfl, h4, h3⟩
  have hlt : ∀ i j (hi : i < parts.length) (hj : j < parts.length), i < j →
      8 * (n * parts[i].1) + 8 * (n * parts[i].2) ≤ 8 * (n * parts[j].1) := fun i j hi hj hij => by
    have := Nat.mul_le_mul_left n (List.pairwise_iff_getElem.mp hruns.before.2 i j hi hj hij)
    rw [Nat.mul_add] at this
    omega
  exact
    { code := hkb
      reserve := hka
      grow := hkf
      register := hkr
      layers := hlay
      entry := hent
      data := rfl
      cnt := rfl
      shape := hsh
      nw := fun r hr => (hrs r hr).1
      aligned := fun t ht => (hR.1 t ht).1.2
      words := deepJob_words h.stack h.bef hN hR.1 hR.2 h.cut hsh
      reads := fun q ⟨r, hr, hq⟩ => (hrs r hr).2 q hq
      outNw := fun i hi => by
        obtain ⟨o, c, e1, e2, -, -, h0, hle⟩ := out i hi
        rw [e1, e2]
        exact (sub_range hO hle h0).1
      outApart := fun i hi j hj hne q hqi hqj => by
        obtain ⟨o, c, e1, e2, e3, e4, h0, hle⟩ := out i hi
        obtain ⟨o', c', e1', e2', e3', e4', h0', hle'⟩ := out j hj
        rw [e1, e2] at hqi
        rw [e1', e2'] at hqj
        obtain ⟨g1, g2, -⟩ := sub_range hO hle h0
        obtain ⟨g1', g2', -⟩ := sub_range hO hle' h0'
        rw [NativeRustcX64.Sym.inRange_iff g1, g2] at hqi
        rw [NativeRustcX64.Sym.inRange_iff g1', g2'] at hqj
        rcases Nat.lt_or_gt_of_ne hne with hij | hij
        · have := hlt i j hi hj hij; omega
        · have := hlt j i hj hi hij; omega
      tls := by
        refine ⟨fun j hj => (h.since.byte h.pre (hix _ (inRange_ofNat hj (by show 16 ≤ 2 ^ 64; decide))).1).1,
          h.more.scratchIndex.2.1, h.more.scratchIndex.2.2.of_agree fun j hj =>
            h.since.keeps h.pre (fun _ hq => .inl hq) (hix _ ?_).1⟩
        rw [BitVec.add_assoc]
        show InRange _ _ (_ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j))
        rw [← BitVec.ofNat_add]
        exact inRange_ofNat (by show 8 + j < 16; omega) (by show 16 ≤ 2 ^ 64; decide)
      dtp := h.more.dtpoff
      cxa := h.more.cxa
      small := by
        have h1 : n * 2 ^ (N - deep) ≤ 2 ^ 55 := h.bef.small
        show (n * 2 ^ (N - deep) + 7) / 8 < 2 ^ 55
        omega }

/-- **The end of the dispatch is `JobDone`.** -/
theorem done (hd : Br1At h.call (h.job ev tb) k 1528 0 st1.data st) :
    JobDone k rt S σ T pool wp cell sc m0 (InRange (g 40) (8 * (n * ps.length))) (h.job ev tb) st1 st := by
  have hp := h.pre'
  have hi : ProverX64V3Clmul.Ntt.RowsDisp.TaskOk h.call := h.since.taskOk h.pre h.more
  have hh : ProverX64V3Clmul.Ntt.RowsDisp.HeadOk h.call := h.since.headOk h.pre h.more fun _ hq => .inl hq
  have hE := hd.ended
  obtain ⟨σ2, ls, hD, L⟩ := hE.dispatchRt (st := st.data) hp hi h.outOk
  have hfr : ∀ i, 8 ≤ i → i < 616 → (i < 32 ∨ 48 ≤ i) → (i < 64 ∨ 68 ≤ i) →
      st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := fun i h1 h2 h3 h4 =>
    hE.frame i h1 h2 ⟨fun x hx => by
      simp only [br1Site, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega, fun x hx => by cases hx⟩
  refine
    { pc := hd.pc
      df := hd.df
      rsp := hd.rsp.trans ?_
      regs := hd.regs
      rt := ⟨σ2, ls, hD, L.new⟩
      kept := L.kept
      same := fun q hq => ?_
      rows := hE.good
      frame := hfr }
  · show rspOf m0 - BitVec.ofNat 64 608 + 8#64 = _
    generalize rspOf m0 = a
    bv_omega
  by_cases hit : q = h.call.it
  · rw [hit]
    exact hE.task.trans hh.zero.symm
  by_cases hret : InRange (rspOf m0) 8 q
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hret
    have := hfr (608 + j) (by omega) (by omega) (by omega) (by omega)
    rwa [← addr_add, BitVec.sub_add_cancel] at this
  refine L.mem q fun hx => hq ?_
  have gone : RtMem σ T sc.lines st1.data.dmem q →
      DispatchMem S σ pool wp T sc { m0 with dmem := st1.data.dmem } q := fun hx => by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
  rcases hx with hx | hx | hx | hx | ⟨r, hr, hx⟩ | ⟨hT, hx | hx⟩
  · exact absurd hx hit
  · exact .inr (h.out_in hx)
  · refine .inl (.inl ?_)
    have hS := h.pre'.geo.1
    have hS1 := h.pre'.geo.2.1
    have hS : S ≤ (rspOf m0).toNat := hS
    have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hS1
    have hlo := rsp_sub (x := rspOf m0) hS
    have hx : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) q := hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hret
    show InRange (rspOf m0 - BitVec.ofNat 64 S) S q
    rw [NativeRustcX64.Sym.inRange_iff (by omega)]
    omega
  · exact .inl (gone hx)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))))
    · rw [List.mem_singleton.mp hr] at hx
      exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))
  · rcases ProverX64V3Clmul.Ntt.RowsDisp.Call.Rec.lateFree_mem hp hT hx with hx | hx
    · exact .inl (.inr (.inr (.inr (.inl (.inl hx)))))
    · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, hx⟩)))))

end AtJob

/-- **What the dispatches of `rows` take of the program and of the runtime**: the places `ka`, `kf`, `kr` of
`do_reserve_and_handle`, `finish_grow` and `register`; `N0` bytes of stack for `run_layers`, `Sd` for a claim and `Sc`
for `__tls_get_addr`, all inside the call's `S`; the contracts of the pool and of the thread-local storage. -/
structure RowsEnv (rt : Runtime) (S : Nat) (cell tb0 : BitVec 64) (off ka kf kr N0 Sd Sc : Nat) : Prop where
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  layers : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0
  tlsStack : Sc + 608 ≤ S
  claimStack : Sd + 1368 ≤ S
  budget : rt.budget + 288 ≤ Sd
  layersStack : rt.budget + N0 + 208 ≤ Sd
  tls : TlsGetAddrSpec rt Sc tb0
  lib : LoneLib rt tb0
  drain : DrainSpecMachine rt Sd cell off

/-- **`rows` of a codeword kept before its deep layers**, from the entry to the return or a stop. `kb` is the place
of the job's closure. -/
theorem rows_before {Sr kb ka kf kr N0 Sd Sc : Nat} (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed (ProverX64V3Clmul.Ntt.BuiltRows.Arm.stage).code kb)
    (hent : Kraken.label! br1Site.tramp = Host.addrOf (kb + 0))
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (h1 : UsizeAt m0.dmem (reg m0 .rdx) 1) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st.data) ∨ MemoryAbort st) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨deep, xs, w, hW⟩ := Before.of_pre hpre hmore h1
  obtain ⟨ev, tb, hN⟩ : ∃ ev tb, NttAt m0.dmem (reg m0 .rsi) ev tb N := by
    obtain ⟨-, -, -, -, ev, tb, hN, -⟩ := hpre
    exact ⟨ev, tb, hN⟩
  refine before_run (ev := ev) (tb := tb) hp hmal hfree hres hSr hpre hmore hW fun cap parts g st1 σ hA hl hs => ?_
  have h : AtJob k rt S σ0 T pool wp cell sc N start deep n lane msg ps xs w m0 cap parts g st1 σ :=
    ⟨hpre, hmore, hW, by omega, hA, hl, hs⟩
  have hR := hA.p.1
  have hcnt : 8 * ps.length < 2 ^ 64 := hW.cnt_lt
  have hlen := hR.runs.length_le
  have hpos : 1 ≤ parts.length := by
    obtain ⟨u, hu, -⟩ := hR.runs.cover 0 hW.ps0
    omega
  refine (ProverX64V3Clmul.Ntt.RowsDisp.br1_dispatch hp h.pre' (hs.taskOk hpre hmore)
    (hs.headOk hpre hmore fun _ hq => .inl hq)
    (h.brJob hN hkb hE.reserve hE.grow hE.register hE.layers hent) h.outOk h.outRo h.argOk hpos hE.tlsStack
    hE.claimStack hE.budget hE.layersStack hE.tls hE.lib hE.drain hA.pc rfl ?_ hR.arm.df ?_ h.br1Pre).mono
      fun st hst => hst.imp (.imp_left fun hc => .of_stop (hc.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits)) h.done
  · refine (hA.m.regs .rsp (.ptr 0 8) rfl).trans ?_
    show (dq.envAt k g st1.data).base 0 + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 608 + 8#64
    rw [Env.base_eq (show (dq.envAt k g st1.data).regions[0]? = some (g 17, 616) from rfl), base17 hA]
    rfl
  · have hv : reg st1.data .r12 = BitVec.ofNat 64 parts.length := (hA.m.regs .r12 (.var 49) rfl).trans hR.g49
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl

end

end

#guard_axioms rows_before

end ProverAsm.Commit.X64.Rows
