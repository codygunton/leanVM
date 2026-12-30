module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Foot
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Step

/-!
# `Segment::spread` (x86-64): the run's invariant

`SCtx`: the call (its run `E`, its entry `m0`, the segment's machine `s` in the tables `h`, the word `v`), `S`
bytes of stack for its callees, `T = S + 160` of its own. The frame is the 168 bytes at `F`, `160`
below the entry's RSP: a callee's return address, 104 bytes of locals, the six pushes, the return
address.

`SInv c x tmp m`: the run from the entry to `m` is a step (`BStep`, `Mem::spread`'s) from the
segment's blocks to those of the machine `x` now and the blocks `tmp` of `spread`'s own (its stack, the
`Vec` it moved out of the links), writing its stack, the segment's bytes and its own cells; the
machine `x` held.

- `SInv.op`, `SInv.onTop`, `SInv.callPre`: the run as an `OpStep`, so the machine at the entry's RSP
  (`SegOn`) and at a call from the body (`SegCallPre`);
- `SInv.off`: a byte of the call's stack or of `spread`'s own blocks is data memory, not the
  runtime's, off all the machine reads (`Foot`);
- `SInv.update`: writes to the stack, `spread`'s own blocks and the segment;
- `SInv.rt`: a call into the runtime that swaps blocks of `spread`'s own;
- `SInv.segCall`: a call on the segment;
- `SInv.post`: the run, no block of its own left, is the call's `SegCallPost`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Execute.WalkMem.Spread (BStep BHeld)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The call of `Segment::spread`.** -/
structure SCtx where
  E : RunCfg
  S : Nat
  σ : RtState
  h : SegHdrs
  s : SegMem GPow
  pg : Nat → BitVec 64
  pgt : BitVec 64
  ga : BitVec 64
  n : Nat
  gh : GPowHdr
  tb : Option GPowHdr
  v : LeanVM.Parameters.E
  m0 : MachineData

namespace SCtx

/-- The run's runtime. -/
abbrev rt (c : SCtx) : Runtime := c.E.rt

/-- The call's stack. -/
abbrev T (c : SCtx) : Nat := c.S + 160

/-- The entry's RSP. -/
abbrev R (c : SCtx) : BitVec 64 := rspOf c.m0

/-- The frame's base, `160` below the entry's RSP. -/
def F (c : SCtx) : BitVec 64 := c.R - 160#64

/-- The segment. -/
def sa (c : SCtx) : BitVec 64 := reg c.m0 .rdi

/-- The word. -/
def vp (c : SCtx) : BitVec 64 := reg c.m0 .rdx

/-- What the run writes besides the blocks and `TABLE`. -/
def W (c : SCtx) (p : BitVec 64) : Prop :=
  scratch c.m0 c.T p ∨ InRange c.sa segBytes p ∨ OwnCells c.s.seg c.pg c.n p

/-- The entry's registers, memory `d`. -/
def top (c : SCtx) (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- **The run's bytes that the call takes**: what `SpreadE` asks, and the run's stack, live blocks and GOT slots. The run keeps all its memory (`full`). -/
structure In [Kraken.Labels] (c : SCtx) : Prop where
  seg : SegIn c.E c.T c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.m0
  v : Reads c.E (InRange c.vp 24)
  stk : ∀ d q, c.E.Stk q → c.E.Rd d q ∧ c.E.Wr d q
  live : ∀ σ d, c.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → c.E.Rd d q ∧ (¬ c.E.Frozen d q → c.E.Wr d q)
  got : ∀ d, ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → c.E.Rd d q
  full : c.E.Full

/-- The call's precondition. -/
structure Pre [Kraken.Labels] (c : SCtx) : Prop where
  acc : c.In
  call : SegCallPre c.rt c.T c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0
  args : SpreadArgs c.σ c.m0 c.T c.sa c.ga c.pgt c.n c.pg c.h c.s c.gh c.tb c.v

end SCtx

/-- The machine in a run: the runtime, the tables, the model's machine, `TABLE`'s blocks. -/
structure St where
  σ : RtState
  h : SegHdrs
  s : SegMem GPow
  tb : Option GPowHdr

/-- Two blocks share no byte. -/
abbrev Ap (a b : Region) : Prop := Apart a.1 a.2 b.1 b.2

/-- **The run from the call to `m`**, with the blocks `tmp` of `spread`'s own. -/
structure SInv [Kraken.Labels] (c : SCtx) (x : St) (tmp : List Region) (m : MachineData) : Prop where
  step : BStep c.rt c.T c.σ c.h.blocks c.tb c.W x.σ (x.h.blocks ++ tmp) x.tb c.m0 m
  held : SegHeld x.σ m.dmem c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb
  kept : Kept c.m0.dmem m.dmem
  g : x.s.mem.g = c.s.mem.g
  rng : SegMem.SameRanges c.s x.s
  empty : ∀ e ∈ emptyCtrls x.h, e ∈ emptyCtrls c.h
  hole : HoleKept c.m0 m
  pos : ∀ b ∈ tmp, 0 < b.2
  nodup : (x.h.blocks ++ tmp).Pairwise Ap
  table : ∀ y, x.tb = some y → ∀ b ∈ y.blocks babyTable, b ∉ tmp
  df : m.df = false

end

public section

variable [Kraken.Labels] {c : SCtx} {x : St} {tmp : List Region} {m m' : MachineData}

/-! ## The entry -/

omit [Kraken.Labels] in
theorem scratchRet_of_scratch' {m : MachineData} {S : Nat} {p : BitVec 64} (hp : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

namespace SCtx.Pre

variable (P : c.Pre)
include P

theorem T_le : c.T ≤ c.R.toNat := P.call.rt.1.1

theorem R_top : c.R.toNat + 8 ≤ 2 ^ 64 := P.call.rt.1.2.1

theorem F_toNat : c.F.toNat = c.R.toNat - 160 := by
  have := P.T_le
  exact toNat_sub_of_le (S := 160) (by unfold SCtx.T at this; omega)

theorem stackNw : NoWrap (c.R - BitVec.ofNat 64 c.T) (c.T + 8) := stack_noWrap P.call.rt.1

theorem stack_iff {p : BitVec 64} :
    scratchRet c.m0 c.T p ↔ c.R.toNat - c.T ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 :=
  ProverX64V3Clmul.KeccakGkr.scratchRet_iff P.T_le P.R_top

theorem scratch_iff {p : BitVec 64} :
    scratch c.m0 c.T p ↔ c.R.toNat - c.T ≤ p.toNat ∧ p.toNat < c.R.toNat :=
  ProverX64V3Clmul.KeccakGkr.scratch_iff P.T_le

/-- **A byte of the call's stack** at the entry: data memory, not the runtime's nor the
segment's blocks'. -/
theorem stack0 {p : BitVec 64} (hp : scratchRet c.m0 c.T p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  have O := P.call.toSegOn
  refine ⟨mapped_byte O.rt.1.2.2 hp, O.rt.2.2.2.1 p hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact not_inRange_of_apart' (O.held.disj.1 b (mem_segRegions hb)) P.stackNw
    (O.stack b (mem_segRegions hb)) hpb hp

/-- A byte `o` past the frame's base, as a number. -/
theorem F_add {o : Nat} (ho : o < 168) : (c.F + BitVec.ofNat 64 o).toNat = c.R.toNat - 160 + o := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.R_top
  unfold SCtx.T at h2
  rw [toNat_add_of_lt (by omega), h1]

theorem frameNw : NoWrap c.F 168 := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.R_top
  unfold SCtx.T at h2
  unfold NoWrap
  omega

/-- A byte of the frame is one of the call's stack. -/
theorem frame_stack {p : BitVec 64} (hp : InRange c.F 168 p) : scratchRet c.m0 c.T p := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  unfold SCtx.T at h2
  rw [SegWalk.inRange_toNat P.frameNw] at hp
  rw [P.stack_iff]
  unfold SCtx.T
  omega

/-- A byte of the frame below the return address is one the run writes. -/
theorem frame_scratch {p : BitVec 64} (hp : InRange c.F 160 p) : scratch c.m0 c.T p := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.frameNw
  unfold SCtx.T at h2
  unfold NoWrap at h3
  rw [SegWalk.inRange_toNat (by unfold NoWrap; omega)] at hp
  rw [P.scratch_iff]
  unfold SCtx.T
  omega

/-- **A callee's stack inside the call's**, RSP at the frame's base or at the entry's. -/
theorem sub {m : MachineData} (hr : rspOf m = c.F ∨ rspOf m = c.R) :
    (∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p) ∧
      ∀ p, scratch m c.S p → scratch c.m0 c.T p := by
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.R_top
  have hm : (rspOf m).toNat = c.R.toNat - 160 ∨ (rspOf m).toNat = c.R.toNat := by
    rcases hr with hr | hr
    · exact .inl (by rw [hr, h1])
    · exact .inr (by rw [hr])
  unfold SCtx.T at h2
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
    rw [P.stack_iff]
    unfold SCtx.T
    omega
  · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hp
    rw [P.scratch_iff]
    unfold SCtx.T
    omega

/-- The stack's writes are no read-only data. -/
theorem stack_ro {p : BitVec 64} (hp : scratch c.m0 c.T p) : ¬ RoByte p := fun hr ↦ by
  obtain ⟨y, hin, -, hca, -⟩ := P.call.toSegOn.ro hr
  exact not_inRange_of_apart' hca.1 P.stackNw hca.2.1 hin (scratchRet_of_scratch' hp)

end SCtx.Pre

/-! ## The run as a step on the machine -/

/-- The own cells are the entry's. -/
theorem SInv.own (h : SInv c x tmp m) : x.s.seg.own = c.s.seg.own := h.rng.1

theorem SInv.live (h : SInv c x tmp m) {b : Region} (hb : b ∈ x.h.blocks ++ tmp) : b ∈ x.σ.live :=
  (h.step.live b).2 (.inr (List.mem_append_left _ hb))

theorem SInv.la (h : SInv c x tmp m) : LiveApart x.σ m.dmem := h.step.frame.2.2.1

/-- A block of `spread`'s own is none of the segment's. -/
theorem SInv.tmp_blocks (h : SInv c x tmp m) {r b : Region} (hr : r ∈ x.h.blocks) (hb : b ∈ tmp) :
    Ap r b :=
  (List.pairwise_append.1 h.nodup).2.2 r hr b hb

theorem SInv.tmp_table (h : SInv c x tmp m) {y : GPowHdr} (hy : x.tb = some y) {b r : Region}
    (hb : b ∈ tmp) (hr : r ∈ y.blocks babyTable) : Ap b r :=
  apart_of_pairwise h.la.2.1 (h.live (List.mem_append_right _ hb))
    ((hy ▸ h.held : SegHeld x.σ m.dmem c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh (some y)).table_live hr)
    fun e ↦ h.table y hy r hr (e ▸ hb)

/-- **The run as an opcode handler's**, the blocks of `spread`'s own its new ones. -/
theorem SInv.op (h : SInv c x tmp m) :
    OpStep c.rt c.T c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (scratch c.m0 c.T) [] x.σ x.h x.s
      x.tb tmp c.m0 m where
  frame := h.step.frame.mono (fun p hp ↦ by
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl (.inr (.inl hp))
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inr hp))) fun p hp ↦ .inl hp
  held := h.held
  g := h.g
  table := h.step.table
  live := by simpa only [List.append_nil] using h.step.live
  handed b hb := by
    rw [List.append_nil]
    exact (h.step.handed b hb).imp_right fun hd ↦ Handed.mono_gift hd fun _ h ↦ .inl h
  tableHanded b hb := Handed.mono_gift (h.step.tableHanded b hb) fun _ h ↦ .inl h
  empty := h.empty
  apart b hb r hr := by
    rcases List.mem_append.1 hr with hr | hr
    · exact Hints.apart_symm (h.tmp_blocks hr hb)
    · obtain ⟨-, y, hy, hr⟩ := mem_tableNew hr
      exact h.tmp_table hy hb hr
  hole := h.hole

/-- **The machine `x` at the entry's RSP**, with the call's stack. -/
theorem SInv.onTop (h : SInv c x tmp m) (P : c.Pre) :
    SegOn c.rt c.T x.σ c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb (c.top m.dmem) :=
  P.call.toSegOn.of_opStep (h.op.congr' (m2 := c.top m.dmem) rfl) rfl P.call.df
    (fun _ hp ↦ P.stack_ro hp) (fun _ _ ↦ not_inRegions_nil) fun _ hp ↦ absurd hp not_inRegions_nil

/-- **A call from the body**: RSP at the frame's base. -/
theorem SInv.callPre (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F) :
    SegCallPre c.rt c.S x.σ c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb m := by
  refine ⟨(h.onTop P).descend (j := 160) hr h.df (fun _ h ↦ h) (fun _ _ ↦ rfl), ?_⟩
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 : c.R.toNat % 16 = 8 := P.call.align
  unfold SCtx.T at h2
  rw [hr, h1]
  omega

/-! ## What the run may write -/

omit [Kraken.Labels] in
theorem fixed_apart {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} [Kraken.Labels] (H : SegHeld σ d sa h s pg pgt ga n gh tb) {r q : Region}
    (hr : r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ∨
      r ∈ gh.blocks s.mem.g) (hq : q ∈ h.blocks) : Ap r q := by
  have hd := H.disj.2
  rw [show segRegions sa ga pgt n pg h gh s.mem.g =
    ((sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g from rfl] at hd
  obtain ⟨h1, -, h2⟩ := List.pairwise_append.1 hd
  rcases hr with hr | hr
  · exact (List.pairwise_append.1 h1).2.2 r hr q hq
  · exact Hints.apart_symm (h2 q (List.mem_append_right _ hq) r hr)

omit [Kraken.Labels] in
theorem mem_segRegions_iff {sa ga pgt : BitVec 64} {n : Nat} {pg : Nat → BitVec 64} {h : SegHdrs}
    {gh : GPowHdr} {t : GPow} {r : Region} : r ∈ segRegions sa ga pgt n pg h gh t ↔
      (r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ∨ r ∈ gh.blocks t) ∨
        r ∈ h.blocks := by
  rw [show segRegions sa ga pgt n pg h gh t =
    ((sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks t from rfl, List.mem_append, List.mem_append]
  tauto

/-- **A byte of `spread`'s own**, its stack or its blocks: data memory, not the runtime's, off the
machine's footprint. -/
theorem SInv.off (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64}
    (hp : scratchRet c.m0 c.T p ∨ InRegions tmp p) :
    (m.dmem.get? p).isSome ∧ ¬ x.σ.own p ∧ ¬ Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb p := by
  rcases hp with hp | ⟨b, hb, hpb⟩
  · have O := h.onTop P
    have hp' : scratchRet (c.top m.dmem) c.T p := hp
    exact ⟨mapped_byte O.rt.1.2.2 hp', O.rt.2.2.2.1 p hp', fun hf ↦ (O.foot hf).2.1 hp'⟩
  have hl := h.live (List.mem_append_right _ hb)
  have hnw : NoWrap b.1 b.2 := (h.la.2.2 b hl).2.1
  have H0 := P.call.toSegOn.held
  have src := h.step.src ⟨b, List.mem_append_right _ hb, hpb⟩
  -- A byte of data memory at the entry, not the runtime's nor the blocks', is no byte of `b`.
  have no : ¬ c.σ.own p → (c.m0.dmem.get? p).isSome → (∀ q ∈ c.h.blocks, ¬ InRange q.1 q.2 p) →
      False := fun h1 h2 h3 ↦ by
    rcases src with h' | h' | ⟨q, hq, hpq⟩
    · exact h1 h'
    · exact not_isNone_of_isSome h2 h'
    · exact h3 q hq hpq
  have qnw : ∀ q ∈ c.h.blocks, NoWrap q.1 q.2 := fun q hq ↦ H0.disj.1 q (mem_segRegions hq)
  refine ⟨mapped_byte (h.la.2.2 b hl).1 hpb, not_own_of_live h.la hl hpb, ?_⟩
  rintro (⟨r, hr, hpr⟩ | (hpT | ⟨y, hy, r, hr, hpr⟩) | ⟨e, he, hpe⟩)
  · rcases mem_segRegions_iff.1 hr with hf | hrb
    · rw [h.g] at hf
      have hr0 : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
        mem_segRegions_iff.2 (.inl hf)
      exact no (H0.notOwned p ⟨r, hr0, hpr⟩) (H0.isSome_of_regions ⟨r, hr0, hpr⟩) fun q hq hpq ↦
        not_inRange_of_apart' (H0.disj.1 r hr0) (qnw q hq) (fixed_apart H0 hf hq) hpr hpq
    · exact not_inRange_of_apart' (h.held.disj.1 r hr) hnw (h.tmp_blocks hrb hb) hpr hpb
  · have hT := H0.table
    exact no (hT.2.2.1 p ⟨_, List.mem_singleton_self _, hpT⟩) (mapped_byte hT.1 hpT) fun q hq hpq ↦
      not_inRange_of_apart' (qnw q hq) hT.2.1 (H0.offTable q (mem_segRegions hq)).1 hpq hpT
  · have hrl := (hy ▸ h.held : SegHeld x.σ m.dmem c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh
      (some y)).table_live hr
    exact not_inRange_of_apart' hnw (h.la.2.2 r hrl).2.1 (h.tmp_table hy hb hr) hpb hpr
  · obtain ⟨hew, hem, heo, -, hea, -⟩ := H0.empty e (h.empty e he)
    exact no (heo p ⟨_, List.mem_singleton_self _, hpe⟩) (mapped_byte hem hpe) fun q hq hpq ↦
      not_inRange_of_apart' hew (qnw q hq) (hea q (mem_segRegions hq)) hpe hpq

/-- A block of `spread`'s own is off the call's stack. -/
theorem SInv.tmp_stack (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64} (hp : InRegions tmp p) :
    ¬ scratchRet c.m0 c.T p := fun hs ↦ by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases h.step.handed b (List.mem_append_right _ hb) with h0 | hd
  · exact (P.stack0 hs).2.2 ⟨b, h0, hpb⟩
  · exact (handed_byte hd hpb).2.2 hs

/-- What a call on the segment writes is of its footprint. -/
theorem SInv.segW_foot (h : SInv c x tmp m) {p : BitVec 64}
    (hp : SegW c.sa x.h x.s.seg c.pg c.n p) : Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb p :=
  .inl (h.held.segW_notOwned hp)

/-- **The blocks held.** -/
theorem SInv.bheld (h : SInv c x tmp m) : BHeld x.σ m.dmem (x.h.blocks ++ tmp) x.tb := by
  refine ⟨fun b hb ↦ ⟨h.live hb, (h.la.2.2 b (h.live hb)).1, (h.la.2.2 b (h.live hb)).2.1⟩,
    fun b hb ↦ ?_, fun y hy b hb ↦ ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact h.held.pos b hb
    · exact h.pos b hb
  · have H : SegHeld x.σ m.dmem c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh (some y) := hy ▸ h.held
    have hpos := tableBlocks_pos H.table.2.2.2.2.2.1 b hb
    refine ⟨H.table_live hb, hpos, fun hbB ↦ ?_⟩
    rcases List.mem_append.1 hbB with hbB | hbB
    · have hap := (H.offTable b (mem_segRegions hbB)).2 y rfl b hb
      unfold Apart at hap
      omega
    · exact h.table y hy b hb hbB

/-- **A byte the run may write now**: of its stack, its own blocks or the segment. -/
theorem SInv.wbyte (h : SInv c x tmp m) (P : c.Pre) {p : BitVec 64}
    (hp : scratch c.m0 c.T p ∨ InRegions tmp p ∨ SegW c.sa x.h x.s.seg c.pg c.n p) :
    (c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p ∨ c.W p) ∧ ¬ x.σ.own p ∧
      (m.dmem.get? p).isSome ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have src : InRegions (x.h.blocks ++ tmp) p →
      c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p ∨ c.W p := fun hq ↦
    (h.step.src hq).imp_right (Or.imp_right .inl)
  rcases hp with hp | ⟨b, hb, hpb⟩ | hp
  · obtain ⟨h1, h2, -⟩ := h.off P (.inl (scratchRet_of_scratch' hp))
    exact ⟨.inr (.inr (.inr (.inl hp))), h2, h1, fun l hl i hi e ↦
      P.call.rt.2.2.2.2.2 l hl i hi (e ▸ scratchRet_of_scratch' hp)⟩
  · obtain ⟨h1, h2, -⟩ := h.off P (.inr ⟨b, hb, hpb⟩)
    exact ⟨src ⟨b, List.mem_append_right _ hb, hpb⟩, h2, h1, fun l hl i hi e ↦
      h.step.frame.2.2.2.2.2.1.2.1 b (h.live (List.mem_append_right _ hb)) l hl i hi (e ▸ hpb)⟩
  · obtain ⟨r, hr, hpr⟩ := h.held.segW_notOwned hp
    refine ⟨?_, h.held.notOwned p ⟨r, hr, hpr⟩, h.held.isSome_of_regions ⟨r, hr, hpr⟩,
      fun l hl i hi e ↦ h.held.got r hr l hl i hi (e ▸ hpr)⟩
    rcases hp with hp | ⟨b, hb, hpb⟩ | hp
    · exact .inr (.inr (.inr (.inr (.inl hp))))
    · exact src ⟨b, List.mem_append_left _ hb, hpb⟩
    · exact .inr (.inr (.inr (.inr (.inr (by
        unfold OwnCells segOwn at hp ⊢; rw [← h.own]; exact hp)))))

/-- **The run's own writes**: to its stack, its own blocks and the segment, whose machine `s'` it
then holds in the tables `h'`; the blocks may pass between the segment and `spread`. -/
theorem SInv.update (h : SInv c x tmp m) (P : c.Pre) {X : BitVec 64 → Prop} {h' : SegHdrs}
    {s' : SegMem GPow} {tmp' : List Region} (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → scratch c.m0 c.T p ∨ InRegions tmp p ∨ SegW c.sa x.h x.s.seg c.pg c.n p)
    (hh : SegHeld x.σ m'.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh x.tb)
    (hg : s'.mem.g = x.s.mem.g) (hrng : SegMem.SameRanges x.s s')
    (he : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls x.h)
    (hB : (x.h.blocks ++ tmp).Perm (h'.blocks ++ tmp')) (hdf : m'.df = false) :
    SInv c ⟨x.σ, h', s', x.tb⟩ tmp' m' where
  step := (h.step.write hk hw (fun p hp ↦ (h.wbyte P (hX p hp)).1)
    (fun p hp ↦ (h.wbyte P (hX p hp)).2.1)
    fun l hl i hi hp ↦ (h.wbyte P (hX _ hp)).2.2.2 l hl i hi rfl).mono (fun _ h ↦ h)
      fun _ ↦ hB.symm.mem_iff
  held := hh
  kept := h.kept.trans hk
  g := hg.trans h.g
  rng := h.rng.trans hrng
  empty e hm := h.empty e (he e hm)
  hole := h.hole.trans (HoleKept.of_sameOutside hw fun p hp ↦ (h.wbyte P (hX p hp)).2.2.1)
  pos b hb := h.bheld.pos b (hB.mem_iff.2 (List.mem_append_right _ hb))
  nodup := (hB.pairwise_iff fun hab ↦ Hints.apart_symm hab).1 h.nodup
  table y hy b hb hbt :=
    (h.bheld.table y hy b hb).2.2 (hB.mem_iff.2 (List.mem_append_right _ hbt))
  df := hdf

/-- **Writes to the stack and `spread`'s own blocks.** -/
theorem SInv.write (h : SInv c x tmp m) (P : c.Pre) {X : BitVec 64 → Prop}
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → scratch c.m0 c.T p ∨ InRegions tmp p) (hdf : m'.df = false) :
    SInv c x tmp m' :=
  h.update P hk hw (fun p hp ↦ (hX p hp).imp_right .inl)
    (h.held.agree hk fun p hf ↦ hw p fun hp ↦
      (h.off P ((hX p hp).imp_left scratchRet_of_scratch')).2.2 hf) rfl (.refl _) (fun _ h ↦ h)
    (List.Perm.refl _) hdf

/-- **The same memory.** -/
theorem SInv.of_same (h : SInv c x tmp m) (P : c.Pre) (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df) :
    SInv c x tmp m' :=
  h.write P (X := fun _ ↦ False) (fun p hp ↦ by rw [hd]; exact hp) (fun p _ ↦ by rw [hd])
    (fun _ h ↦ h.elim) (hdf.trans h.df)

/-- **The invariant at the call.** -/
theorem SCtx.Pre.sinv0 (P : c.Pre) : SInv c ⟨c.σ, c.h, c.s, c.tb⟩ [] c.m0 := by
  have O := P.call.toSegOn
  have hd := O.held.disj.2
  rw [show segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g =
    ((c.sa, segBytes) :: (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) ++ c.h.blocks ++
      c.gh.blocks c.s.mem.g from rfl] at hd
  refine ⟨(BStep.of_writes (W := fun _ ↦ False) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
    (fun b hb ↦ (O.held.live b hb).1) (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h) (fun b ↦ by simp)).mono (fun _ h ↦ h.elim) (fun b ↦ Iff.rfl), O.held,
    fun _ h ↦ h, rfl, .refl _, fun _ h ↦ h, fun _ _ hn ↦ hn, fun _ h ↦ absurd h List.not_mem_nil, ?_,
    fun _ _ _ _ h ↦ absurd h List.not_mem_nil, O.df⟩
  rw [List.append_nil]
  exact (List.pairwise_append.1 (List.pairwise_append.1 hd).1).2.1

/-! ## A call into the runtime -/

/-- **The machine under a runtime** that keeps its blocks, the g-power table's and `TABLE`'s
live, and owns no byte of its footprint it did not. -/
theorem SegHeld.of_rt_blocks {σ σ' : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlive : ∀ b, (b ∈ h.blocks ∨ b ∈ gh.blocks s.mem.g ∨
      ∃ y, tb = some y ∧ b ∈ y.blocks babyTable) → b ∈ σ'.live)
    (hown : ∀ p, Foot sa h s pg pgt ga n gh tb p → σ'.own p → σ.own p) :
    SegHeld σ' d sa h s pg pgt ga n gh tb :=
  { H with
    live := fun b hb ↦ ⟨hlive b (.inl hb), (H.live b hb).2⟩
    gLive := fun b hb ↦ ⟨hlive b (.inr (.inl hb)), (H.gLive b hb).2⟩
    table := by
      have ht := H.table
      have hno : NotOwned σ' [(addrOf tableLabel, tableBytes)] := fun p ⟨r, hr, hin⟩ ho ↦ by
        rw [List.mem_singleton.1 hr] at hin
        exact ht.2.2.1 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inl (.inl hin))) ho)
      cases tb with
      | none => exact ⟨ht.1, ht.2.1, hno, ht.2.2.2.1, ht.2.2.2.2⟩
      | some y =>
        obtain ⟨hm, hnw, -, hgot, hw, hg, hw2, hbl, hdj, hco⟩ := ht
        exact ⟨hm, hnw, hno, hgot, hw, hg, hw2,
          fun b hb ↦ ⟨hlive b (.inr (.inr ⟨y, rfl, hb⟩)), (hbl b hb).2⟩, hdj, hco⟩
    notOwned := fun p hp ho ↦ H.notOwned p hp (hown p (.inl hp) ho)
    empty := fun c hc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := H.empty c hc
      refine ⟨h1, h2, fun p ⟨r, hr, hin⟩ ho ↦ ?_, h4⟩
      rw [List.mem_singleton.1 hr] at hin
      exact h3 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inr ⟨c, hc, hin⟩)) ho) }

/-- **A call into the runtime that swaps blocks of `spread`'s own**: given the blocks `os` and a
part `slot` of the frame, which the runtime does not own after, it leaves the blocks `ns` live, each
one of `os` or handed out; the rest of the frame and of `spread`'s blocks keep their bytes. -/
theorem SInv.rt (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F ∨ rspOf m = c.R) {σ' : RtState}
    {os ns rest : List Region} {slot : BitVec 64 → Prop} (htmp : tmp.Perm (os ++ rest))
    (hpost : RtPostRel c.rt c.S x.σ σ' (fun q ↦ slot q ∨ InRegions os q) (InRegions os) m m')
    (hslot : ∀ q, slot q → scratch c.m0 c.T q ∧ ¬ σ'.own q)
    (hlive : ∀ b, b ∈ σ'.live ↔ b ∈ ns ∨ (b ∈ x.σ.live ∧ b ∉ os))
    (hns : ∀ b ∈ ns, 0 < b.2 ∧ (b ∈ os ∨ Handed c.S x.σ σ' (InRegions os) m m' b.1 b.2))
    (hnsP : ns.Pairwise Ap) (hhole : HoleKept m m') (hdf : m'.df = false) :
    SInv c { x with σ := σ' } (ns ++ rest) m' ∧
      ∀ q, (scratchRet c.m0 c.T q ∧ ¬ scratch m c.S q ∧ ¬ slot q) ∨ InRegions rest q →
        m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hsub, hsubW⟩ := P.sub hr
  have hB := h.bheld
  have hla' : LiveApart σ' m'.dmem := hpost.2.2.1
  have ost : ∀ b ∈ os, b ∈ tmp := fun b hb ↦ htmp.mem_iff.2 (List.mem_append_left _ hb)
  have rst : ∀ b ∈ rest, b ∈ tmp := fun b hb ↦ htmp.mem_iff.2 (List.mem_append_right _ hb)
  have hk : Kept m.dmem m'.dmem := P.acc.full.kept h.step.frame.2.1 hpost.2.1 hla' (fun q ⟨b, hb, hq⟩ ↦
    ⟨b, h.live (List.mem_append_right _ (ost b hb)), hq⟩) hpost.1.2
  have hpw : (x.h.blocks ++ (os ++ rest)).Pairwise Ap :=
    ((htmp.append_left x.h.blocks).pairwise_iff fun hab ↦ Hints.apart_symm hab).1 h.nodup
  obtain ⟨hX, hOR, hXO⟩ := List.pairwise_append.1 hpw
  obtain ⟨-, hR, hOr⟩ := List.pairwise_append.1 hOR
  have self : ∀ {b : Region}, 0 < b.2 → ¬ Ap b b := fun h0 hab ↦ by
    unfold Ap Apart at hab
    omega
  have opos : ∀ b ∈ os, 0 < b.2 := fun b hb ↦ h.pos b (ost b hb)
  have xno : ∀ b ∈ x.h.blocks, b ∉ os := fun b hb hbo ↦
    self (opos b hbo) (hXO b hb b (List.mem_append_left _ hbo))
  have rno : ∀ b ∈ rest, b ∉ os := fun b hb hbo ↦ self (opos b hbo) (hOr b hbo b hb)
  have tno : ∀ y, x.tb = some y → ∀ b ∈ y.blocks babyTable, b ∉ os := fun y hy b hb hbo ↦
    h.table y hy b hb (ost b hbo)
  -- A block of the footprint is no block of `spread`'s.
  have footNo : ∀ r : Region, (∀ p, InRange r.1 r.2 p → Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh
      x.tb p) → r ∉ os := fun r hr hro ↦
    (h.off P (.inr ⟨r, ost r hro, Hints.inRange_off0 (opos r hro)⟩)).2.2
      (hr _ (Hints.inRange_off0 (opos r hro)))
  -- The bytes of a live block not of `os`.
  have solid : ∀ b ∈ x.σ.live, b ∉ os → ∀ q, InRange b.1 b.2 q →
      ¬ (x.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions os q) := fun b hb hbo q hq hh ↦ by
    rcases hh with hh | hh | ⟨o, ho, hqo⟩
    · exact not_own_of_live h.la hb hq hh
    · exact not_isNone_of_isSome (mapped_byte (h.la.2.2 b hb).1 hq) hh
    · have hol := h.live (List.mem_append_right _ (ost o ho))
      exact not_inRange_of_apart' (h.la.2.2 o hol).2.1 (h.la.2.2 b hb).2.1
        (apart_of_pairwise h.la.2.1 hol hb fun e ↦ hbo (e ▸ ho)) hqo hq
  -- A new block against a live one that stays.
  have newAp : ∀ b ∈ ns, ∀ r ∈ x.σ.live, r ∉ os → 0 < r.2 → (b ∈ os → Ap b r) → Ap b r :=
    fun b hb r hr hro hrp h1 ↦ by
      rcases (hns b hb).2 with hbo | hd
      · exact h1 hbo
      · exact apart_of_bytes hd.2.1 (h.la.2.2 r hr).2.1 (hns b hb).1 hrp fun p hpb hpr ↦
          solid r hr hro p hpr (handed_byte hd hpb).1
  have liveX : ∀ b ∈ x.h.blocks, b ∈ σ'.live := fun b hb ↦
    (hlive b).2 (.inr ⟨h.live (List.mem_append_left _ hb), xno b hb⟩)
  have liveR : ∀ b ∈ rest, b ∈ σ'.live := fun b hb ↦
    (hlive b).2 (.inr ⟨h.live (List.mem_append_right _ (rst b hb)), rno b hb⟩)
  have liveT : ∀ y, x.tb = some y → ∀ b ∈ y.blocks babyTable, b ∈ σ'.live := fun y hy b hb ↦
    (hlive b).2 (.inr ⟨(hB.table y hy b hb).1, tno y hy b hb⟩)
  have liveB : ∀ b ∈ x.h.blocks ++ (ns ++ rest), b ∈ σ'.live := fun b hb ↦ by
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact liveX b hb
    · exact (hlive b).2 (.inl hb)
    · exact liveR b hb
  have posB : ∀ b ∈ x.h.blocks ++ (ns ++ rest), 0 < b.2 := fun b hb ↦ by
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact h.held.pos b hb
    · exact (hns b hb).1
    · exact h.pos b (rst b hb)
  -- `TABLE`'s blocks are none of the new ones.
  have tabN : ∀ y, x.tb = some y → ∀ b ∈ y.blocks babyTable, b ∉ ns ++ rest := fun y hy b hb hbn ↦ by
    obtain ⟨h1, h2, -⟩ := hB.table y hy b hb
    rcases List.mem_append.1 hbn with hbn | hbn
    · rcases (hns b hbn).2 with hbo | hd
      · exact tno y hy b hb hbo
      · exact solid b h1 (tno y hy b hb) _ (Hints.inRange_off0 h2)
          (handed_byte hd (Hints.inRange_off0 h2)).1
    · exact h.table y hy b hb (rst b hbn)
  have hfr : Frame c.rt x.σ σ' (scratch m c.S) (fun q ↦ slot q ∨ InRegions os q) m m' :=
    Frame.of_postRel hpost fun _ ↦ .inr
  have inB : ∀ q, InRegions os q → InRegions (x.h.blocks ++ tmp) q := fun q ⟨o, ho, hq⟩ ↦
    ⟨o, List.mem_append_right _ (ost o ho), hq⟩
  have hs2 : BStep c.rt c.S x.σ (x.h.blocks ++ tmp) x.tb (scratch c.m0 c.T) σ'
      (x.h.blocks ++ (ns ++ rest)) x.tb m m' := by
    refine ⟨⟨fun q _ ↦ hk q, hfr.2.1, hfr.2.2.1, fun q hq ↦ hfr.2.2.2.1 q fun hh ↦ hq ?_, fun q hq ↦ ?_,
      hfr.2.2.2.2.2⟩, fun _ ↦ rfl, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hh with hh | hh | (hh | hh) | hh
      · exact .inl hh
      · exact .inr (.inl (.inr (.inr (hsubW q hh))))
      · exact .inr (.inl (.inr (.inr (hslot q hh).1)))
      · exact .inr (.inr (.inl (inB q hh)))
      · exact .inr (.inr (.inr hh))
    · rcases hfr.2.2.2.2.1 q hq with hh | hh | hh | hh
      · exact .inl hh
      · exact .inr (.inl hh)
      · exact absurd hq (hslot q hh).2
      · exact .inr (.inr (inB q hh))
    · rw [tableNew_self, List.append_nil, hlive b]
      simp only [List.mem_append]
      have ht : b ∈ tmp ↔ b ∈ os ∨ b ∈ rest := by rw [htmp.mem_iff, List.mem_append]
      constructor
      · rintro (hb | ⟨hb, hbo⟩)
        · exact .inr (.inr (.inl hb))
        · by_cases hx : b ∈ x.h.blocks
          · exact .inr (.inl hx)
          · by_cases hr : b ∈ rest
            · exact .inr (.inr (.inr hr))
            · exact .inl ⟨hb, by rw [ht]; tauto⟩
      · rintro (⟨hb, hbn⟩ | hb | hb | hb)
        · exact .inr ⟨hb, fun hbo ↦ hbn (.inr (ost b hbo))⟩
        · exact .inr ⟨h.live (List.mem_append_left _ hb), xno b hb⟩
        · exact .inl hb
        · exact .inr ⟨h.live (List.mem_append_right _ (rst b hb)), rno b hb⟩
    · simp only [List.mem_append] at hb ⊢
      rcases hb with hb | hb | hb
      · exact .inl (.inl hb)
      · rcases (hns b hb).2 with hbo | hd
        · exact .inl (.inr (ost b hbo))
        · exact .inr (Handed.mono_gift hd inB)
      · exact .inl (.inr (rst b hb))
    · rw [tableNew_self] at hb
      exact absurd hb List.not_mem_nil
  have hh2 : BHeld σ' m'.dmem (x.h.blocks ++ (ns ++ rest)) x.tb := by
    refine ⟨fun b hb ↦ ⟨liveB b hb, (hla'.2.2 b (liveB b hb)).1, (hla'.2.2 b (liveB b hb)).2.1⟩, posB,
      fun y hy b hb ↦ ⟨liveT y hy b hb, (hB.table y hy b hb).2.1, fun hbB ↦ ?_⟩⟩
    rcases List.mem_append.1 hbB with hbB | hbB
    · exact (hB.table y hy b hb).2.2 (List.mem_append_left _ hbB)
    · exact tabN y hy b hb hbB
  -- What the call leaves: bytes of the footprint, of the frame and of the rest.
  have keep : ∀ q, ¬ x.σ.own q → (m.dmem.get? q).isSome → ¬ scratch m c.S q → ¬ slot q →
      ¬ InRegions os q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hfr.2.2.2.1 q fun hh ↦ by
      rcases hh with hh | hh | (hh | hh) | hh
      · exact h1 hh
      · exact h3 hh
      · exact h4 hh
      · exact h5 hh
      · exact not_isNone_of_isSome h2 hh
  have O := h.onTop P
  have footNot : ∀ q, Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb q →
      ¬ scratchRet c.m0 c.T q ∧ ¬ InRegions os q := fun q hq ↦
    ⟨fun hs ↦ (h.off P (.inl hs)).2.2 hq, fun ⟨o, ho, hqo⟩ ↦
      (h.off P (.inr ⟨o, ost o ho, hqo⟩)).2.2 hq⟩
  have hheld : SegHeld σ' m'.dmem c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb := by
    refine SegHeld.of_rt_blocks (h.held.agree hk fun q hq ↦ ?_) (fun b hb ↦ ?_)
      fun q hq ho ↦ ?_
    · obtain ⟨n1, n2⟩ := footNot q hq
      obtain ⟨o1, -, o3⟩ := O.foot hq
      exact keep q o1 o3 (fun hs ↦ n1 (hsub q (scratchRet_of_scratch' hs)))
        (fun hs ↦ n1 (scratchRet_of_scratch' (hslot q hs).1)) n2
    · rcases hb with hb | hb | ⟨y, hy, hb⟩
      · exact liveX b hb
      · exact (hlive b).2 (.inr ⟨(h.held.gLive b hb).1, footNo b fun p hp ↦
          .inl ⟨b, mem_segRegions_iff.2 (.inl (.inr hb)), hp⟩⟩)
      · exact liveT y hy b hb
    · obtain ⟨n1, n2⟩ := footNot q hq
      obtain ⟨-, -, o3⟩ := O.foot hq
      rcases hfr.2.2.2.2.1 q ho with hh | hh | hh | hh
      · exact hh
      · exact absurd hh (not_isNone_of_isSome o3)
      · exact absurd (scratchRet_of_scratch' (hslot q hh).1) n1
      · exact absurd hh n2
  refine ⟨⟨(BStep.trans P.call.rt.2.2.1 P.call.held.live h.step hB hs2 hh2
    fun q hq _ ↦ P.stack0 hq).mono (fun q hq ↦ hq.elim id .inl) fun _ ↦ Iff.rfl, hheld, h.kept.trans hk, h.g, h.rng,
    h.empty, h.hole.trans hhole, fun b hb ↦ posB b (List.mem_append_right _ hb), ?_, tabN, hdf⟩,
    fun q hq ↦ ?_⟩
  · refine List.pairwise_append.2 ⟨hX, List.pairwise_append.2 ⟨hnsP, hR, fun b hb r hr ↦ ?_⟩,
      fun r hr b hb ↦ ?_⟩
    · exact newAp b hb r (h.live (List.mem_append_right _ (rst r hr))) (rno r hr)
        (h.pos r (rst r hr)) fun hbo ↦ hOr b hbo r hr
    · rcases List.mem_append.1 hb with hb | hb
      · exact Hints.apart_symm (newAp b hb r (h.live (List.mem_append_left _ hr)) (xno r hr)
          (h.held.pos r hr) fun hbo ↦ Hints.apart_symm (hXO r hr b (List.mem_append_left _ hbo)))
      · exact hXO r hr b (List.mem_append_right _ hb)
  · rcases hq with ⟨h1, h2, h3⟩ | hq
    · obtain ⟨o1, o2, -⟩ := h.off P (.inl h1)
      exact keep q o2 o1 h2 h3 fun ⟨o, ho, hqo⟩ ↦ h.tmp_stack P ⟨o, ost o ho, hqo⟩ h1
    · obtain ⟨b, hb, hqb⟩ := hq
      have hqt : InRegions tmp q := ⟨b, rst b hb, hqb⟩
      obtain ⟨o1, o2, -⟩ := h.off P (.inr hqt)
      have hs := h.tmp_stack P hqt
      exact keep q o2 o1 (fun hh ↦ hs (hsub q (scratchRet_of_scratch' hh)))
        (fun hh ↦ hs (scratchRet_of_scratch' (hslot q hh).1)) fun hh ↦
          solid b (h.live (List.mem_append_right _ (rst b hb))) (rno b hb) q hqb (.inr (.inr hh))

/-! ## A call on the segment -/

/-- **A call on the segment**, returned: the machine `s'` held, `spread`'s own blocks and the frame
above the callee's stack as they were. -/
theorem SInv.segCall (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F) {s' : SegMem GPow}
    {ret : SegHdrs → MachineData → Prop}
    (hpost : SegCallPost c.rt c.S x.σ c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb s' (fun _ ↦ False)
      ret m m') (hrng : SegMem.SameRanges x.s s') :
    ∃ x' : St, x'.s = s' ∧ SInv c x' tmp m' ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ ret x'.h m' ∧
      ∀ q, (scratchRet c.m0 c.T q ∧ ¬ scratch m c.S q) ∨ InRegions tmp q →
        m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hsub, hsubW⟩ := P.sub (.inl hr)
  obtain ⟨σ', h', tb', hsv, hdf, hs, hret⟩ := SegStep.of_post hpost
  have hB := h.bheld
  have hla' : LiveApart σ' m'.dmem := hs.frame.2.2.1
  have hl' := hs.held
  have hk : Kept m.dmem m'.dmem := P.acc.full.kept h.step.frame.2.1 hs.frame.2.1 hla' (fun q ⟨b, hb, hq⟩ ↦
    ⟨b, h.live (List.mem_append_left _ hb), hq⟩) hs.frame.1
  -- A block of `spread`'s own holds no byte the call may hand out.
  have tsolid : ∀ b ∈ tmp, ∀ q, InRange b.1 b.2 q →
      ¬ (x.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions x.h.blocks q) := fun b hb q hq hh ↦ by
    obtain ⟨o1, o2, o3⟩ := h.off P (.inr ⟨b, hb, hq⟩)
    rcases hh with hh | hh | hh
    · exact o2 hh
    · exact not_isNone_of_isSome o1 hh
    · exact o3 (h.segW_foot (segW_of_blocks hh))
  have tno : ∀ b ∈ tmp, b ∉ x.h.blocks := fun b hb hbx ↦
    tsolid b hb _ (Hints.inRange_off0 (h.pos b hb)) (.inr (.inr ⟨b, hbx, Hints.inRange_off0 (h.pos b hb)⟩))
  have tlive : ∀ b ∈ tmp, b ∈ σ'.live := fun b hb ↦
    (hs.live b).2 (.inl ⟨h.live (List.mem_append_right _ hb), tno b hb⟩)
  have inB : ∀ q, InRegions x.h.blocks q → InRegions (x.h.blocks ++ tmp) q := fun q ⟨o, ho, hq⟩ ↦
    ⟨o, List.mem_append_left _ ho, hq⟩
  have hs2 : BStep c.rt c.S x.σ (x.h.blocks ++ tmp) x.tb c.W σ' (h'.blocks ++ tmp) tb' m m' := by
    refine ⟨hs.frame.mono (fun q hq ↦ ?_) inB, hs.table, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦
      Handed.mono_gift (hs.tableHanded b hb) inB⟩
    · rcases hq with (hq | hq | hq) | hq | hq | hq
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inl (inB q hq)
      · exact .inr (.inr (.inr (.inr (by unfold OwnCells segOwn at hq ⊢; rw [← h.own]; exact hq))))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (hsubW q hq)))
      · exact hq.elim
    · rw [hs.live b]
      simp only [List.mem_append]
      have h1 : b ∈ tmp → b ∈ x.σ.live ∧ b ∉ x.h.blocks := fun hb ↦
        ⟨h.live (List.mem_append_right _ hb), tno b hb⟩
      tauto
    · rcases List.mem_append.1 hb with hb | hb
      · exact (hs.handed b hb).imp (List.mem_append_left _) fun hd ↦ Handed.mono_gift hd inB
      · exact .inl (List.mem_append_right _ hb)
  have liveB : ∀ b ∈ h'.blocks ++ tmp, b ∈ σ'.live := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact (hl'.live b hb).1
    · exact tlive b hb
  have tab' : ∀ y, tb' = some y → ∀ b ∈ y.blocks babyTable, b ∉ tmp := fun y hy b hb hbt ↦ by
    cases ht : x.tb with
    | some z =>
      have e : tb' = x.tb := hs.table (by rw [ht]; rfl)
      exact h.table y (e ▸ hy) b hb hbt
    | none =>
      have hbn : b ∈ tableNew x.tb tb' := by rw [ht, hy]; exact hb
      have h0 := Hints.inRange_off0 (b := b.1) (h.pos b hbt)
      exact tsolid b hbt _ h0 (handed_byte (hs.tableHanded b hbn) h0).1
  have hd := hl'.disj.2
  rw [show segRegions c.sa c.ga c.pgt c.n c.pg h' c.gh s'.mem.g =
    ((c.sa, segBytes) :: (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) ++ h'.blocks ++
      c.gh.blocks s'.mem.g from rfl] at hd
  have hX' : h'.blocks.Pairwise Ap := (List.pairwise_append.1 (List.pairwise_append.1 hd).1).2.1
  have hnd : (h'.blocks ++ tmp).Pairwise Ap := by
    refine List.pairwise_append.2 ⟨hX', (List.pairwise_append.1 h.nodup).2.1, fun r hr b hb ↦ ?_⟩
    rcases hs.handed r hr with h0 | hd
    · exact h.tmp_blocks h0 hb
    · exact apart_of_bytes hd.2.1 (h.la.2.2 b (h.live (List.mem_append_right _ hb))).2.1
        (hl'.pos r hr) (h.pos b hb) fun p hpr hpb ↦ tsolid b hb p hpb (handed_byte hd hpr).1
  have hh2 : BHeld σ' m'.dmem (h'.blocks ++ tmp) tb' := by
    refine ⟨fun b hb ↦ ⟨liveB b hb, (hla'.2.2 b (liveB b hb)).1, (hla'.2.2 b (liveB b hb)).2.1⟩,
      fun b hb ↦ (List.mem_append.1 hb).elim (hl'.pos b) (h.pos b), fun y hy b hb ↦ ?_⟩
    have H : SegHeld σ' m'.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh (some y) := hy ▸ hl'
    have hpos := tableBlocks_pos H.table.2.2.2.2.2.1 b hb
    refine ⟨H.table_live hb, hpos, fun hbB ↦ ?_⟩
    rcases List.mem_append.1 hbB with hbB | hbB
    · have hap := (H.offTable b (mem_segRegions hbB)).2 y rfl b hb
      unfold Apart at hap
      omega
    · exact tab' y hy b hb hbB
  have I' : SInv c ⟨σ', h', s', tb'⟩ tmp m' :=
    ⟨(BStep.trans P.call.rt.2.2.1 P.call.held.live h.step hB hs2 hh2
      fun q hq _ ↦ P.stack0 hq).mono (fun q hq ↦ hq.elim id id) fun _ ↦ Iff.rfl, hl', h.kept.trans hk, hs.g.trans h.g,
      h.rng.trans hrng, fun e he ↦ h.empty e (hs.empty e he), h.hole.trans hs.hole, h.pos, hnd, tab',
      hdf⟩
  refine ⟨_, rfl, I', hsv, hret, fun q hq ↦ hs.frame.2.2.2.1 q fun hh ↦ ?_⟩
  have hq' : scratchRet c.m0 c.T q ∨ InRegions tmp q := hq.imp_left (·.1)
  obtain ⟨o1, o2, o3⟩ := h.off P hq'
  obtain ⟨-, -, o3'⟩ := I'.off P hq'
  rcases hh with hh | (hh | hh | hh | hh) | hh | hh
  · exact o2 hh
  · exact o3 (h.segW_foot hh)
  · exact o3' (.inr (.inl hh))
  · rcases hq with hq | hq
    · exact hq.2 hh
    · exact h.tmp_stack P hq (hsub q (scratchRet_of_scratch' hh))
  · exact hh
  · exact o3 (h.segW_foot (segW_of_blocks hh))
  · exact not_isNone_of_isSome o1 hh

/-! ## The run's bytes -/

/-- The call's stack is the run's. -/
theorem SCtx.Pre.stkE (P : c.Pre) {q : BitVec 64} (hq : scratchRet c.m0 c.T q) (d : DataMem) : c.E.Rd d q ∧ c.E.Wr d q :=
  P.acc.stk d q (P.acc.seg.stk q hq)

/-- No byte of a block of `spread`'s own is frozen. -/
theorem SInv.tmp_thaw (h : SInv c x tmp m) (P : c.Pre) {q : BitVec 64} (hq : InRegions tmp q) : ¬ c.E.Frozen m.dmem q := fun hf ↦
  (h.off P (.inr hq)).2.2 ((P.acc.seg.frozen x.σ m.dmem m.dmem x.tb h.held.table (fun _ _ ↦ rfl) q hf).elim (fun ht ↦ .inr (.inl ht))
    fun ⟨b, hb, hq⟩ ↦ .inl ⟨b, mem_segRegions_iff.2 (.inl (.inr (h.g ▸ hb))), hq⟩)

/-- **A block of `spread`'s own** is the run's. -/
theorem SInv.tmpE (h : SInv c x tmp m) (P : c.Pre) {q : BitVec 64} (hq : InRegions tmp q) : c.E.Rd m.dmem q ∧ c.E.Wr m.dmem q :=
  (P.acc.live x.σ m.dmem h.step.frame.2.1 h.la q (let ⟨b, hb, hq⟩ := hq; ⟨b, h.live (List.mem_append_right _ hb), hq⟩)).imp_right
    fun hw ↦ hw (h.tmp_thaw P hq)

/-- **A block of the segment's** is the run's, also while the run writes the segment and its blocks. -/
theorem SInv.blkE' (h : SInv c x tmp m) (P : c.Pre) {d' : DataMem} {X : BitVec 64 → Prop} (hk : Kept m.dmem d') (hw : SameOutside m.dmem d' X)
    (hX : ∀ q, X q → InRange c.sa segBytes q ∨ InRegions x.h.blocks q) {b : Region} (hb : b ∈ x.h.blocks) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : c.E.Rd d' q ∧ c.E.Wr d' q := by
  have reg : ∀ {p}, InRange c.sa segBytes p ∨ InRegions x.h.blocks p → InRegions (segRegions c.sa c.ga c.pgt c.n c.pg x.h c.gh x.s.mem.g) p :=
    fun hp ↦ hp.elim (fun hp ↦ ⟨_, List.mem_cons_self, hp⟩) fun ⟨b, hb, hp⟩ ↦ ⟨b, mem_segRegions hb, hp⟩
  refine (P.acc.live x.σ d' (c.rt.inv_frame x.σ _ _ h.step.frame.2.1 fun p hp ↦ hw p fun h' ↦ h.held.notOwned p (reg (hX p h')) hp)
    (ProverX64V3Clmul.Runtime.LiveApart.of_kept h.la hk) q ⟨b, (h.held.live b hb).1, hq⟩).imp_right fun hw' ↦ hw' fun hf ↦ ?_
  have hb' : InRange c.sa segBytes q ∨ InRegions x.h.blocks q := .inr ⟨b, hb, hq⟩
  exact (P.acc.seg.frozen x.σ m.dmem d' x.tb h.held.table (fun p hp ↦ hw p fun h' ↦ h.held.off_table (reg (hX p h')) hp) q hf).elim
    (h.held.off_table (reg hb')) fun hg ↦ h.held.off_g hb' (h.g.symm ▸ hg)

/-- **A block of the segment's** is the run's. -/
theorem SInv.blkE (h : SInv c x tmp m) (P : c.Pre) {b : Region} (hb : b ∈ x.h.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    c.E.Rd m.dmem q ∧ c.E.Wr m.dmem q :=
  h.blkE' P (X := fun _ ↦ False) (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) hb hq

/-- **What a call from the body takes.** -/
theorem SInv.segIn (h : SInv c x tmp m) (P : c.Pre) {m1 : MachineData} (hr : rspOf m1 = c.F) :
    SegIn c.E c.S c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh m1 where
  stk q hq := P.acc.seg.stk q ((P.sub (.inl hr)).1 q hq)
  seg := P.acc.seg.seg
  own d q hq := P.acc.seg.own d q (by unfold OwnCells segOwn at hq ⊢; rwa [← h.own])
  cells k hk hr := P.acc.seg.cells k hk (h.rng.reads ▸ hr)
  pgt := P.acc.seg.pgt
  ga := P.acc.seg.ga
  gblocks := by rw [h.g]; exact P.acc.seg.gblocks
  empty e he := P.acc.seg.empty e (h.empty e he)
  consts := P.acc.seg.consts
  pools := P.acc.seg.pools
  frozen := by rw [h.g]; exact P.acc.seg.frozen
  paged k hk := P.acc.seg.paged k (by unfold segOwn at hk ⊢; rwa [← h.own])

/-! ## The end -/

/-- **The run is the call's postcondition**: no block of its own left, the callee-saved registers
the entry's. -/
theorem SInv.post (h : SInv c x [] m) (hsv : ∀ r, calleeSaved r = true → reg m r = reg c.m0 r) :
    SegCallPost c.rt c.T c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb x.s (fun _ ↦ False)
      (fun _ _ ↦ True) c.m0 m := by
  have hb : x.h.blocks ++ [] = x.h.blocks := List.append_nil _
  have hs : SegStep c.rt c.T c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb (scratch c.m0 c.T) x.σ
      x.h x.s x.tb c.m0 m := {
    frame := h.step.frame.mono (fun p hp ↦ by
      rcases hp with hp | hp | hp | hp | hp
      · exact .inl (.inr (.inl hp))
      · exact .inr (.inl hp)
      · exact .inr (.inr hp)
      · exact .inl (.inl hp)
      · exact .inl (.inr (.inr hp))) fun _ hp ↦ hp
    held := h.held
    g := h.g
    table := h.step.table
    live := hb ▸ h.step.live
    handed := hb ▸ h.step.handed
    tableHanded := h.step.tableHanded
    empty := h.empty
    hole := h.hole }
  exact hs.post hsv h.df (fun _ hp ↦ .inl hp) trivial

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
