module

public import ProverAsm.Layout.TableFill.Facts
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.DispKit.Pub
public import ProverX64V3Clmul.Runtime.DispKit.Join

/-!
# `Table::fill`: the dispatch kit's context at the head

A fill's dispatch runs in the kit's context `kctx O c w0`: the fill's runtime and pool, `IN_TASK` and `WORKER_ID`
(holding `w0`), the workers' scratches; the kit's frame from `8` bytes below the fill's frame's bottom (`fb O c`, RSP
`fb + 8` at the head, the kit's `16`) to the entry's return address (`K.fsz = O.fsz + 16`); the callees' stack the
`c.S - O.fsz` bytes below it. The kit's call's stack is then the fill's (`kstk_iff`).

`headInv_of`: the kit's facts at the head (`HeadInv`) from the entry's (`Entry`), in memory that differs from the
entry's only on the call's stack and in `filled` (`HeadMem`), the runtime the entry's, the scratches holding the
entry's lines.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.DispKit
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (inRange_add InRange.exists not_inRange_of_apart')
open ProverX64V3Clmul.Runtime (Statics PubPre PubBytes RtAt.of_same)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The kit's context of a fill's dispatch**, `WORKER_ID` holding `w0`. -/
def kctx (O : Offs) (c : Call) (w0 : Nat) : DispCtx :=
  ⟨c.rt, ⟨c.T, c.pool, c.wp, c.it, c.cell, w0, c.sc.tbs, c.sc.off⟩, fb O c - 8#64,
    rspOf c.m0 - BitVec.ofNat 64 c.S, c.S - O.fsz⟩

/-- **The kit's context of a fill's dispatch with `T` threads**, `WORKER_ID` holding `w0`: `kctx`'s with the workers that
exist for `T`, and, the pool not set up, with `TOPOLOGY`'s threads. -/
def kctxT (O : Offs) (c : Call) (w0 T : Nat) : DispCtx :=
  ⟨c.rt, ⟨T, c.pool, c.wp, c.it, c.cell, w0, c.sc.tbs, c.sc.off⟩, fb O c - 8#64,
    rspOf c.m0 - BitVec.ofNat 64 c.S, c.S - O.fsz⟩

/-- **Memory at the head**, the runtime at `σc`: data memory kept since the entry; the entry's data memory changed only
on the `S` bytes of stack, in `filled` and in the runtime's memory; the runtime in memory (`RtAt`), with the entry's
live blocks and threads, owning only what it owned or was unmapped at the entry (`__tls_get_addr`'s call, `AfterTls`). -/
def HeadMem (c : Call) (σc : RtState) (d : DataMem) : Prop :=
  Kept c.m0.dmem d ∧
    (∀ p, ¬ scratch c.m0 c.S p → ¬ InRange (off c.ctx 96) 8 p → ¬ c.σ.own p → (c.m0.dmem.get? p).isSome →
      d.get? p = c.m0.dmem.get? p) ∧
    RtAt c.rt σc d ∧ σc.live = c.σ.live ∧ (∀ p, σc.own p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone) ∧ SameThreads c.σ σc

/-- **`HeadInv` but the pool's state**, of a dispatch's head with the pool set up or not: the call's stack, the runtime,
the scratches of the workers that exist and the shared bytes. What the calls' premises and the dispatch's end need. -/
structure HeadOff (K : DispSite) (x : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) :
    Prop where
  fr : FrameOk K x
  stkMapped : ∀ q, K.Stk x q → (d.dmem.get? q).isSome
  stackX : ∀ q, K.Stk x q → ¬ x.X.Shared lines d.dmem q
  stkOwn : ∀ q, K.Stk x q → ¬ σc.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk x (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt x.rt σc d.dmem
  tls : TlsScratch σc x.X.T x.X.tbs x.X.off lines d.dmem
  own : ∀ q, x.X.Shared lines d.dmem q → ¬ σc.own q ∧
    ((∀ i < x.X.T, ¬ InRange (scratchCell (x.X.tbs i) x.X.off) scratchCellBytes q) → GotApart q 1)
  mapped : ∀ q, x.X.Shared lines d.dmem q → (d.dmem.get? q).isSome
  linesApart : ∀ i < x.X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → ¬ x.X.Fixed d.dmem q
  got : ∀ q, q = x.X.it ∨ (2 ≤ x.X.T ∧ PoolMem x.X.p x.X.wp x.X.T d.dmem q) → GotApart q 1

/-- The frame's numbers the kit asks: `16`-aligned, nonempty, with `8` bytes of callees' stack below. -/
structure FrameNums (O : Offs) (c : Call) : Prop where
  al : O.fsz % 16 = 0
  pos : 0 < O.fsz
  le : O.fsz + 8 ≤ c.S

end

section
variable [Kraken.Labels] {O : Offs} {c : Call} {K : DispSite} (he : Entry c) (hO : FrameNums O c)
  (hK : K.fsz = O.fsz + 16)
include he hO hK

/-- **The fill's frame is the kit's.** -/
theorem kframeOk (w0 : Nat) : FrameOk K (kctx O c w0) := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  have hal := he.align
  have := hO.al; have := hO.pos; have := hO.le
  have e1 : (fb O c).toNat = (rspOf c.m0).toNat - O.fsz := rsp_sub (by omega)
  have e2 : (fb O c - 8#64).toNat = (rspOf c.m0).toNat - O.fsz - 8 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rsp_sub (by omega), e1]
  have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S := rsp_sub h0
  refine ⟨show 8 ≤ c.S - O.fsz by omega, ?_, ?_, by rw [hK]; omega, ?_⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S - O.fsz - 8) = (fb O c - 8#64).toNat
    rw [e2, e3]; omega
  · show (fb O c - 8#64).toNat + K.fsz ≤ 2 ^ 64
    rw [e2, hK]; omega
  · show (fb O c - 8#64).toNat % 16 = 0
    rw [e2]; omega

omit he in
/-- **The kit's call's stack is the fill's.** -/
theorem kstk_iff (w0 : Nat) {q : BitVec 64} : K.Stk (kctx O c w0) q ↔ scratchRet c.m0 c.S q := by
  have := hO.le
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - O.fsz - 8 + K.fsz) q ↔ _
  rw [hK, show c.S - O.fsz - 8 + (O.fsz + 16) = c.S + 8 by omega]
  rfl

end

end

public section

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- A byte of a region of `L` apart from a region `r'` is not one of `r'`'s. -/
theorem not_in_of_apart {r r' : BitVec 64 × Nat} (hr : r ∈ c.ws ++ vtR ++ tlR) (hr' : r' ∈ c.ws ++ vtR ++ tlR)
    (hap : Apart r.1 r.2 r'.1 r'.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ InRange r'.1 r'.2 q := fun hq' ↦
  not_inRange_of_apart' hap (he.reg hr (pos_of_inRange hq)).1.1 (he.reg hr' (pos_of_inRange hq')).1.1 hq hq'

/-- The nonempty written regions and vtables are pairwise apart. -/
theorem pw_wsvt : ((c.ws ++ vtR).filter (0 < ·.2)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
  pw_filter_left he.regions.2

/-- `filled` and `IN_TASK` are apart. -/
theorem filled_it : Apart (off c.ctx 96) 8 c.it 1 := by
  have h : ((c.a.regions ++ [(off c.ctx 96, 8), (c.it, 1)]).filter
      fun r : BitVec 64 × Nat ↦ decide (0 < r.2)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := pw_filter_left (pw_wsvt he)
  rw [List.filter_append, List.pairwise_append] at h
  have h2 := h.2.1
  have e : [(off c.ctx 96, 8), (c.it, 1)].filter (fun r : BitVec 64 × Nat ↦ decide (0 < r.2)) =
      [(off c.ctx 96, 8), (c.it, 1)] := rfl
  rw [e] at h2
  exact List.rel_of_pairwise_cons h2 (List.mem_singleton_self _)

/-- A nonempty write region and a nonempty vtable region are apart. -/
theorem ws_vt {r r' : BitVec 64 × Nat} (hr : r ∈ c.ws) (hr' : r' ∈ vtR) (hp : 0 < r.2) (hp' : 0 < r'.2) :
    Apart r.1 r.2 r'.1 r'.2 :=
  rel_filter_append (pw_wsvt he) hr hr' hp hp'

omit he in
theorem filled_ws_mem : (off c.ctx 96, 8) ∈ c.ws := List.mem_append_right _ (List.mem_cons_self ..)

omit he in
theorem it_ws_mem : (c.it, 1) ∈ c.ws := List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

omit he in
theorem filled_mem : (off c.ctx 96, 8) ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_left _ filled_ws_mem)

omit he in
theorem it_mem : (c.it, 1) ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_left _ it_ws_mem)

omit he in
/-- A byte of `filled` is one of the write regions. -/
theorem filled_ws {q : BitVec 64} (h : InRange (off c.ctx 96) 8 q) : InRegions c.ws q := ⟨_, filled_ws_mem, h⟩

/-- A byte the dispatch reads is off the stack, none of the runtime's, no GOT slot's, and none of the scratches' or
the write regions'. -/
theorem dr_off {q : BitVec 64} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      ¬ InRegions c.ws q := by
  obtain ⟨h1, h2, h3, h4⟩ := he.reads q h
  exact ⟨h1, h2, h3, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩,
    fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩⟩

/-- A scratch's byte (a cell's or a line's) is off the stack and none of the write regions'. -/
theorem sc_off {q : BitVec 64} (h : InRegions (c.sc.regions c.T) q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions c.ws q := by
  obtain ⟨r, hr, hin⟩ := h
  refine ⟨not_inRange_of_apart' (he.scr hr hin).2 (he.scr hr hin).1 (stack_nw he) hin, fun hw ↦ ?_⟩
  obtain ⟨r', hr', hin'⟩ := hw
  exact he.scratch q ⟨r, hr, hin⟩ ⟨r', List.mem_append_left _ hr', hin'⟩

/-- A write region's byte is none of the runtime's and no GOT slot's. -/
theorem ws_own {q : BitVec 64} (h : InRegions c.ws q) : ¬ c.σ.own q ∧ GotApart q 1 := by
  obtain ⟨r, hr, hin⟩ := h
  have hr' : r ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_left _ hr)
  obtain ⟨⟨hnw, -⟩, hown, hgot⟩ := he.reg hr' (pos_of_inRange hin)
  obtain ⟨i, hi, rfl⟩ := InRange.exists hin
  refine ⟨hown i hi, fun l hl j hj hq ↦ ?_⟩
  obtain ⟨k, hk, he'⟩ := InRange.exists hq
  obtain rfl : k = 0 := by omega
  rw [BitVec.add_zero] at he'
  exact hgot l hl j hj (he' ▸ inRange_add _ hi)

/-- A byte of a region of `L` apart from `filled`, data memory, is kept at the head. -/
theorem keep_reg {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) {r : BitVec 64 × Nat}
    (hr : r ∈ c.ws ++ vtR ++ tlR) (hap : Apart r.1 r.2 (off c.ctx 96) 8) {q : BitVec 64} (hq : InRange r.1 r.2 q)
    (hm : (c.m0.dmem.get? q).isSome) : d.get? q = c.m0.dmem.get? q :=
  hd.2.1 q (fun hs ↦ not_inRange_of_apart' (he.reg hr (pos_of_inRange hq)).1.2 (he.reg hr (pos_of_inRange hq)).1.1 (stack_nw he) hq
      (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)))
    (not_in_of_apart he hr filled_mem hap hq) (by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact (he.reg hr (pos_of_inRange hq)).2.1 i hi) hm

omit he in
/-- A byte the dispatch reads is one the pool reads. -/
theorem dr_reads {q : BitVec 64} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q :=
  .inl h

/-- A byte the dispatch reads is data memory at the entry. -/
theorem dr_mapped {q : BitVec 64} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome :=
  he.pool.reads_mapped (dr_reads h)

/-- A byte the dispatch reads is kept at the head. -/
theorem keep_dr {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) {q : BitVec 64}
    (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) : d.get? q = c.m0.dmem.get? q :=
  hd.2.1 q (fun hs ↦ (dr_off he h).1 (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)))
    (fun hf ↦ (dr_off he h).2.2.2.2 (filled_ws hf)) (dr_off he h).2.1 (dr_mapped he h)

omit [Kraken.Labels] he in
theorem line_mem {i : Nat} (hi : i < c.T) : lineBlock (c.sc.lines i) ∈ c.sc.regions c.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

omit [Kraken.Labels] he in
theorem cell_mem {i : Nat} (hi : i < c.T) :
    (scratchCell (c.sc.tbs i) c.sc.off, scratchCellBytes) ∈ c.sc.regions c.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩

/-- A `SCRATCH` cell's byte is kept at the head. -/
theorem keep_cell {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (h : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) : d.get? q = c.m0.dmem.get? q := by
  have hsc : InRegions (c.sc.regions c.T) q := ⟨_, cell_mem hi, h⟩
  exact hd.2.1 q (fun hs ↦ (sc_off he hsc).1 (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)))
    (fun hf ↦ (sc_off he hsc).2 (filled_ws hf)) ((he.tls i hi).2.2.2.1 q h).1
    (he.pool.reads_mapped (.inr ⟨i, hi, h⟩))

/-- `IN_TASK`'s byte is kept at the head. -/
theorem keep_it {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) {q : BitVec 64} (h : InRange c.it 1 q) :
    d.get? q = c.m0.dmem.get? q :=
  keep_reg he hd it_mem ((filled_it he).elim .inr .inl) h (by
    obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.wsMapped _ it_ws_mem j hj)

/-- The pool ready at the head. -/
theorem ready_head (hr : c.Th = c.T) {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) :
    PoolReady σc c.T c.pool c.wp c.cell c.sc d := by
  refine PoolReady.of_agree (he.ready hr) hd.2.2.2.2.2 hd.2.2.1.2.1 (fun q _ hq ↦ hd.1 q hq)
    (fun q hq _ ↦ ?_) (fun b h ↦ hd.2.2.2.1 ▸ h) (fun b h ↦ hd.2.2.2.1 ▸ h) hd.2.2.2.2.1
  rcases hq with h | ⟨i, hi, h⟩
  · exact keep_dr he hd h
  · exact keep_cell he hd hi h

omit he in
/-- A byte of a block `b` of bytes off the GOT slots is off them. -/
theorem gotApart_in {b q : BitVec 64} {n : Nat} (hg : GotApart b n) (h : InRange b n q) : GotApart q 1 := by
  intro l hl j hj hq
  obtain ⟨k, hk, he'⟩ := InRange.exists hq
  obtain rfl : k = 0 := by omega
  rw [BitVec.add_zero] at he'
  exact hg l hl j hj (he' ▸ h)

/-- A byte of a scratch line is none of the runtime's, off the GOT slots, mapped. -/
theorem line_facts {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (h : InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q) :
    ¬ c.σ.own q ∧ GotApart q 1 ∧ (c.m0.dmem.get? q).isSome ∧
      ∀ b ∈ c.σ.live, ∀ p, InRange b.1 b.2 p → lineBlock (c.sc.lines i) ∈ c.σ.live := by
  have hpos : 0 < (c.sc.lines i).2 := by
    have : 0 < (lineBlock (c.sc.lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    exact Nat.pos_of_mul_pos_left this
  have hl := (he.tls i hi).2.1 hpos
  have hla := he.rtPre.2.2.1
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  exact ⟨hla.1 _ hl j hj, gotApart_in (he.rtPre.2.2.2.2.1.2.1 _ hl) h, (hla.2.2 _ hl).1 j hj, fun _ _ _ _ ↦ hl⟩

/-- **The workers' scratches at the head**, those of the workers that exist. -/
theorem tls_head {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) :
    TlsScratch σc c.T c.sc.tbs c.sc.off c.sc.lines d := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.tls i hi
  refine ⟨h1.of_sameOutside (R := fun q ↦ d.get? q ≠ c.m0.dmem.get? q) hd.1 (fun q hq ↦ by_contra hq)
    (fun j hj _ hne ↦ hne (keep_cell he hd hi (inRange_add _ hj))), fun h ↦ hd.2.2.2.1 ▸ h2 h, h3,
    fun q hq ↦ ⟨fun ho ↦ ?_, (h4 q hq).2⟩, (congrFun hd.2.2.2.2.2.1 i).trans h5,
    fun q hq ↦ ⟨hd.1 q (h6 q hq).1, fun ho ↦ ?_, (h6 q hq).2.2⟩,
    fun q hq b hb ↦ h7 q hq b (hd.2.2.2.1 ▸ hb)⟩
  · exact (hd.2.2.2.2.1 q ho).elim (h4 q hq).1 (not_isNone_of_isSome (he.pool.reads_mapped (.inr ⟨i, hi, hq⟩)))
  · exact (hd.2.2.2.2.1 q ho).elim (h6 q hq).2.1 (not_isNone_of_isSome (h6 q hq).1)

/-- **A shared byte at the head**, the pool set up or not: one the dispatch reads, `IN_TASK`'s or a scratch line's. -/
theorem shared_head {O : Offs} {w0 : Nat} {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) (q : BitVec 64)
    (h : (kctx O c w0).X.Shared c.sc.lines d q) :
    DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ InRange c.it 1 q ∨
      ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := by
  rcases h with (⟨-, h⟩ | h | h) | (h | h | h) | h | h
  · exact .inl (.inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of
      (fun hT _ hq ↦ keep_dr he hd (.inl ⟨hT, .inr (.inl hq)⟩)) q).mp h))
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr (.inl h)
  · exact .inl (.inr (.inr (.inr (.inl h))))

/-- **The kit's context at the head but the pool's state** (`HeadOff`), the pool set up or not, the runtime the entry's
and the scratches holding the entry's lines, in memory changed since the entry only on the call's stack and in
`filled`. -/
theorem headOff_of {O : Offs} {K : DispSite} (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16) {d : MachineData}
    {σc : RtState} (hd : HeadMem c σc d.dmem) (w0 : Nat) : HeadOff K (kctx O c w0) σc c.sc.lines d := by
  have hst : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  have hpm : ∀ q, PoolMem c.pool c.wp c.T d.dmem q → PoolMem c.pool c.wp c.T c.m0.dmem q := fun q h ↦
    (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT _ hq ↦ keep_dr he hd (.inl ⟨hT, .inr (.inl hq)⟩)) q).mp h
  have hsh := shared_head he hd (O := O) (w0 := w0)
  have itR : ∀ {q}, InRange c.it 1 q → InRegions c.ws q := fun h ↦ ⟨_, it_ws_mem, h⟩
  have itStk : ∀ {q}, InRange c.it 1 q → ¬ scratchRet c.m0 c.S q := fun h ↦
    not_inRange_of_apart' (he.reg it_mem Nat.one_pos).1.2 (he.reg it_mem Nat.one_pos).1.1 (stack_nw he) h
  have ownc : ∀ q, ¬ c.σ.own q → (c.m0.dmem.get? q).isSome → ¬ σc.own q := fun q h1 h2 ho ↦
    (hd.2.2.2.2.1 q ho).elim h1 (not_isNone_of_isSome h2)
  have stkm : ∀ q, scratchRet c.m0 c.S q → (c.m0.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    exact he.rtPre.1.2.2 j hj
  have hdr := fun {q} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) ↦ dr_off he h
  have itm : ∀ {q}, InRange c.it 1 q → (c.m0.dmem.get? q).isSome := fun h ↦ by
    obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.wsMapped _ it_ws_mem j hj
  exact {
    fr := kframeOk he hO hK w0
    stkMapped := fun q hq ↦ hd.1 _ (stkm q (hst hq))
    stackX := fun q hq hs ↦ by
      rcases hsh q hs with h | h | ⟨i, hi, h⟩
      · exact (hdr h).1 (hst hq)
      · exact itStk h (hst hq)
      · exact (sc_off he ⟨_, line_mem hi, h⟩).1 (hst hq)
    stkOwn := fun q hq ↦ ownc q (he.rtPre.2.2.2.1 q (hst hq)) (stkm q (hst hq))
    stkGot := fun l hl i hi hq ↦ he.rtPre.2.2.2.2.2 l hl i hi (hst hq)
    rt := hd.2.2.1
    tls := tls_head he hd
    own := fun q hs ↦ by
      rcases hsh q hs with h | h | ⟨i, hi, h⟩
      · exact ⟨ownc q (hdr h).2.1 (dr_mapped he h), fun _ ↦ (hdr h).2.2.1⟩
      · exact ⟨ownc q (ws_own he (itR h)).1 (itm h), fun _ ↦ (ws_own he (itR h)).2⟩
      · exact ⟨ownc q (line_facts he hi h).1 (line_facts he hi h).2.2.1, fun _ ↦ (line_facts he hi h).2.1⟩
    mapped := fun q hs ↦ by
      rcases hsh q hs with h | h | ⟨i, hi, h⟩
      · exact hd.1 _ (dr_mapped he h)
      · exact hd.1 _ (itm h)
      · exact hd.1 _ (line_facts he hi h).2.2.1
    linesApart := fun i hi q hq hf ↦ by
      have hsc : InRegions (c.sc.regions c.T) q := ⟨_, line_mem hi, hq⟩
      rcases hf with ⟨-, h⟩ | h | h
      · exact (hdr (.inl (hpm q h))).2.2.2.1 hsc
      · exact (sc_off he hsc).2 (itR h)
      · rcases h with (h | h | h) | h | h
        · exact (hdr (.inr (.inl h))).2.2.2.1 hsc
        · exact (hdr (.inr (.inr (.inl h)))).2.2.2.1 hsc
        · exact (hdr (.inr (.inr (.inr (.inr h))))).2.2.2.1 hsc
        · exact (sc_off he hsc).2 (itR h)
        · exact (hdr (.inr (.inr (.inr (.inl h))))).2.2.2.1 hsc
    got := fun q h ↦ by
      rcases h with rfl | ⟨-, h⟩
      · exact (ws_own he (itR (ProverX64V3Clmul.DispKit.inRange_self _))).2
      · exact (hdr (.inl (hpm q h))).2.2.1 }

/-- **The statics, `IN_TASK` and `WORKER_ID` at the head**, `T` threads. -/
theorem pub_head {σc : RtState} {d : DataMem} (hd : HeadMem c σc d) {T : Nat} (ht : TopologyAt T d) {w0 : Nat}
    (hw0 : ProverAsm.Runtime.WordAt c.m0.dmem c.cell 8 w0) (hlt : w0 < T) : PubPre T c.it c.cell w0 σc d := by
  have itw : InRegions c.ws c.it := ⟨_, it_ws_mem, ProverX64V3Clmul.DispKit.inRange_self _⟩
  have hdr := fun {q} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) ↦ dr_off he h
  refine ⟨ht, he.inTask.of_agree fun i hi ↦ keep_it he hd (inRange_add _ hi),
    hw0.of_agree fun i hi ↦ keep_dr he hd (.inr (.inr (.inr (.inl (inRange_add _ hi))))), hlt,
    he.shared.2.1, he.shared.2.2.1, he.panic.1.1, fun h ↦ ?_, fun h ↦ ?_, fun ho ↦ ?_, (ws_own he itw).2⟩
  · have hd' : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem c.it := by
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
    exact (hdr hd').2.2.2.2 itw
  · exact (hdr (.inr (.inr (.inr (.inl h))))).2.2.2.2 itw
  · refine (hd.2.2.2.2.1 _ ho).elim (ws_own he itw).1 (not_isNone_of_isSome ?_)
    have := he.wsMapped _ it_ws_mem 0 Nat.one_pos
    rwa [show (c.it, 1).1 + 0#64 = c.it from BitVec.add_zero _] at this

omit [Kraken.Labels] he in
/-- The bytes of the closure's vtable's slot `call`, in the vtable. -/
theorem vt_slot {a : BitVec 64} {i : Nat} (hi : i < 8) :
    InRange a (vtableCall + 8) (a + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := by
  rw [add_add_ofNat]; exact inRange_add _ (by unfold vtableCall; omega)

omit [Kraken.Labels] he in
/-- A fill's job's vtable is one of `vtR`. -/
theorem vt_mem [Kraken.Labels] {K : DispSite} (hvt : (K.vt, K.tramp) ∈ tableFillVtables) :
    (addrOf K.vt, vtableCall + 8) ∈ vtR := by
  simp only [vtR, ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables, List.map_append,
    List.map_map, List.mem_append, List.mem_map]
  exact .inl ⟨_, hvt, rfl⟩

/-- **The closure's vtable at the head**: its slot the trampoline, off the call's stack, the shared bytes and the
runtime's memory. -/
theorem vt_head {O : Offs} {K : DispSite} (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (hvt : (K.vt, K.tramp) ∈ tableFillVtables) {d : MachineData} {σc : RtState} (hd : HeadMem c σc d.dmem) (w0 : Nat) :
    VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
      ∀ i < 8, ¬ K.Stk (kctx O c w0) (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
        ¬ (kctx O c w0).X.Shared c.sc.lines d.dmem (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
        ¬ σc.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := by
  have hst : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  have hvr : (addrOf K.vt, vtableCall + 8) ∈ vtR := vt_mem hvt
  have hvr' : (addrOf K.vt, vtableCall + 8) ∈ c.ws ++ vtR ++ tlR := List.mem_append_left _ (List.mem_append_right _ hvr)
  have hin : ∀ i < 8, InRange (addrOf K.vt) (vtableCall + 8)
      (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ vt_slot hi
  have hvs := he.vts _ hvt
  have hvp : 0 < (addrOf K.vt, vtableCall + 8).2 := Nat.succ_pos _
  refine ⟨⟨hvs.1.of_agree fun i hi ↦ keep_reg he hd hvr' (ws_vt he filled_ws_mem hvr (Nat.succ_pos _) hvp |>.elim .inr .inl) (hin i hi)
      (hvs.1.1 i hi), hvs.2⟩, fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun ho ↦ ?_⟩⟩
  · exact not_inRange_of_apart' (he.reg hvr' hvp).1.2 (he.reg hvr' hvp).1.1 (stack_nw he) (hin i hi) (hst h)
  · rcases shared_head he hd _ h with h | h | ⟨j, hj, h⟩
    · exact (he.reads _ h).2.2.2 ⟨_, List.mem_append_right _ (List.mem_append_right _ hvr), hin i hi⟩
    · exact not_in_of_apart he hvr' it_mem (ws_vt he it_ws_mem hvr Nat.one_pos hvp |>.elim .inr .inl) (hin i hi) h
    · exact he.scratch _ ⟨_, line_mem hj, h⟩ ⟨_, List.mem_append_right _ hvr, hin i hi⟩
  · refine (hd.2.2.2.2.1 _ ho).elim ?_ (not_isNone_of_isSome (hvs.1.1 i hi))
    obtain ⟨j, hj, e⟩ := InRange.exists (hin i hi)
    rw [e]
    exact (he.reg hvr' hvp).2.1 j hj

/-- **The kit's context at the head**, the runtime the entry's and the scratches holding the entry's lines, in
memory changed since the entry only on the call's stack and in `filled`, `WORKER_ID` holding the entry's `w0`. -/
theorem headInv_of (hr : c.Th = c.T) {O : Offs} {K : DispSite} (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (htb : c.sc.tbs 0 = c.tb) (hvt : (K.vt, K.tramp) ∈ tableFillVtables) {d : MachineData}
    {σc : RtState} (hd : HeadMem c σc d.dmem) {w0 : Nat} (hw0 : ProverAsm.Runtime.WordAt c.m0.dmem c.cell 8 w0)
    (hlt : w0 < c.T) : HeadInv K (kctx O c w0) σc c.sc.lines d := by
  have hpr := ready_head he hr hd
  have hF := headOff_of he hO hK hd w0
  have hvt' := vt_head he hO hK hvt hd w0
  refine ⟨hF.fr, hF.stkMapped, hF.stackX, hF.stkOwn, hF.stkGot, hF.rt, pub_head he hd hpr.1.1 hw0 hlt, ?_, hF.tls,
    hF.own, hF.mapped, hF.linesApart, hvt'.1, fun i hi ↦ ⟨(hvt'.2 i hi).1, (hvt'.2 i hi).2.1⟩⟩
  intro hT
  have := hpr.1.2.1 hT
  rw [htb] at this
  exact this

end

end

end ProverAsm.Layout.TableFill
