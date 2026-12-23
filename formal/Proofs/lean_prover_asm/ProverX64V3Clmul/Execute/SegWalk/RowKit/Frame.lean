module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import Elf.X64.Sym.Cfg.Got

/-!
# An opcode handler's row piece (x86-64): the cuts' frame

The pieces of `walk::<Segment>`'s opcode handlers that call on the segment's machine and push a row
(`Machine::bump`, `Machine::row`, the row's push: `Xor`/`Mul`, `Set`, `Deref`, `Jump`) run their
cuts over the same frame: region 0 the frame below the loop's RSP `R` (ghost 17, `R - 8`: a frame
offset `o` is the region's `o + 8`), region 1 the segment (ghost 20, 272 bytes), region 2
`malloc`'s GOT slot (ghost 27, read-only, its word `.label "malloc"`); the regions from 3 on hold
what the code reaches through a pointer it loaded, born (the segment's blocks and own cells, the
rows' blocks: what the callees may write) unless read-only.

This is `Arith/Row`'s frame (`Arith.Row.Setup`) for any op: the piece's context `RC` carries the
handler's writes `fw` in place of `Xor`/`Mul`'s tag and cell, and its precondition `RC.Pre` the
handler's state between its pieces as fields (`OpEnd` for `fw`, the step, the rows, the machine on
its segment) rather than one op's `Mid`.

- `rs0`, `baseWords`, `kitDirty`, `mkCut`: the cuts' regions, the words every cut keeps (the
  segment's pointer, the pending counts' and the fixups' `RawVec`s, `malloc`'s GOT slot, the pc),
  where they may write (`kitDirty` and the piece's own ranges);
- `RC`, `RC.O`, `RC.OutU`, `RC.Pre`, `RC.Gh`, `RC.PF`, `RC.At`, `RC.gE`;
- `got_facts`: `malloc`'s GOT slot, its word, its place.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (out_frame out_seg not_out below_of_window)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The cuts -/

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17), the segment (ghost 20), `malloc`'s GOT slot (ghost 27). -/
def rs0 : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (27, 8)]

/-- The words every cut keeps: the segment (`0(%rsp)`), the pending counts' and the fixups'
`RawVec`s (`176`, `488`); `malloc`'s GOT slot; the pc (`u32` at `12`, ghost 33). -/
def baseWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 184, 8, .ptr 1 48⟩, ⟨0, 496, 8, .ptr 1 24⟩,
    ⟨2, 0, 8, .label "malloc"⟩, ⟨0, 20, 4, .var 33⟩]

/-- Where every piece may write: a callee's return slot, the drain's scratch at `48`, `96` and
`192`; the segment. A piece adds its own ranges (its table's header and count, its bump's
scratch). -/
def kitDirty : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272)]

/-- A cut at `i`: the base regions and `more`, born unless read-only; the dirty ranges `kitDirty`,
the piece's `D` and the born regions. -/
def mkCut (D : List (Nat × Nat × Nat)) (i : Nat) (more : List (Nat × Nat))
    (regs : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int) := [])
    (ret : Nat := 0) (ro : List Nat := []) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := baseWords ++ ws
  aliases := al
  dirty := kitDirty ++ D ++ ((List.range more.length).filter (fun j ↦ !ro.contains (3 + j))).map
    fun j ↦ (3 + j, 0, (more[j]?.map (·.2)).getD 0)
  born := ((List.range more.length).map (3 + ·)).filter (fun j ↦ !ro.contains j)
  ret := ret
  labels := [(gotLabel "malloc", 2)]
  ro := 2 :: ro

/-! ## The piece's context -/

/-- **The piece's context**: the handler's, its writes `fw`, the machine `s` at the piece's entry
`m` in the runtime `σ`, the tables `h` and `TABLE` `tb`. -/
structure RC where
  c : OpCtx
  fw : BitVec 64 → Prop
  s : SegMem GPow
  m : MachineData
  σ : RtState
  h : SegHdrs
  tb : Option GPowHdr

/-- A handler's context at the machine `s` on its segment at `m`. -/
def pctx (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ', h := h', s := s, tb := tb', m0 := m }

namespace RC

/-- The piece's handler context. -/
abbrev ctx (r : RC) : HCtx := pctx r.c r.σ r.h r.s r.tb r.m

/-- **The callees' outer memory**: `FrameAddress.Out` of the piece's context, the rows' blocks. -/
def O [Kraken.Labels] (r : RC) (p : BitVec 64) : Prop :=
  FrameAddress.Out r.ctx p ∨ InRegions (rowBlocks r.c.rs) p

/-- What the piece's callees and its born regions write: the outer memory, or what was not data
memory at the entry. -/
def OutU [Kraken.Labels] (r : RC) (_ : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  r.O p ∨ Unm r.m p

/-- **The piece's precondition** at its entry `m`: the handler's entry (`OpPre`); the handler's
end so far for its writes `fw`; the machine `s` stepped from the handler's entry (`SegStep`), the
rows' tables in place, the machine on its segment (`SegOn`, `FrameOk`), the lookups apart from
`TABLE`, the rows apart from the machine (`RowsOff`); RSP's alignment, the frame's words the
pieces reload. -/
structure Pre [Kraken.Labels] (r : RC) : Prop where
  op : OpPre r.c
  mid : OpEnd r.c r.fw r.m
  step : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
    r.c.tb r.c.W r.σ r.h r.s r.tb r.c.m0 r.m
  rows : RowsAt r.σ r.m.dmem r.c.R r.s.seg r.c.rs
  on : SegOn r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.m
  fr : FrameOk r.σ r.m.dmem r.c.R r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
  lk : ∀ l ∈ lookupLabels, OffTable r.tb [(addrOf l, 16)]
  off : RowsOff r.c r.h r.s r.tb
  /-- The handler's entry, for chaining the piece's step (`SegStep.trans`). -/
  entry : rspOf r.c.m0 = r.c.R ∧ LiveApart r.c.σ r.c.m0.dmem ∧ BlocksLive r.c.σ r.c.m0.dmem r.c.h.blocks
  own : r.s.seg.own = r.c.s.seg.own
  align : r.c.R.toNat % 16 = 0
  segW : WordAt r.m.dmem r.c.R 8 r.c.sa.toNat
  pendW : WordAt r.m.dmem (r.c.R + 176#64) 8 (r.c.sa + 48#64).toNat
  fixW : WordAt r.m.dmem (r.c.R + 488#64) 8 (r.c.sa + 24#64).toNat
  pcW : WordAt r.m.dmem (r.c.R + 12#64) 4 r.c.pc

/-- **The ghosts every cut keeps**: the frame, the segment, `malloc`'s GOT slot, the pc. -/
structure Gh [Kraken.Labels] (r : RC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = r.c.R - 8#64
  sa : g 20 = r.c.sa
  got : g 27 = gotAddr "malloc"
  pc : g 33 = BitVec.ofNat 64 r.c.pc

/-- **The piece's facts at a cut**: the ghosts, the direction flag clear, the cut's own `Q`. -/
def PF [Kraken.Labels] (r : RC) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ d.df = false ∧ Q g d

/-- **At cut `B` of the piece**, its own facts `Q`. -/
abbrev At [Host] (k : Nat) (r : RC) (B : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k r.m 8 r.O r.OutU B (r.PF Q) g st

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; the segment, the GOT slot, the
pc, and the piece's own `x` from `18` on (its cell, its tag). -/
def gE [Kraken.Labels] (r : RC) (x : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG r.m 8 j
  else if j = 20 then r.c.sa else if j = 27 then gotAddr "malloc"
  else if j = 33 then BitVec.ofNat 64 r.c.pc else x j

end RC

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **The piece's machine is a handler's frame**: its context `pctx`, on its segment. -/
theorem Pre.hf (P : r.Pre) : HFrame r.ctx where
  rsp := P.mid.rsp
  on := P.on
  align := P.align
  frame := P.fr
  lookupsOff := P.lk

/-- The regions of a cut over the frame, the segment and the GOT slot, then `more`. -/
theorem regions_rs0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions =
      (g 17, 2808) :: (g 20, 272) :: (g 27, 8) :: more.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs0]

/-- The regions of a cut with the ghosts `Gh`. -/
theorem regions_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).regions =
      (r.c.R - 8#64, 2808) :: (r.c.sa, 272) :: (gotAddr "malloc", 8) ::
        more.map fun p ↦ (g p.1, p.2) := by
  rw [regions_rs0 hrs, hg.base, hg.sa, hg.got]

/-- The bases of the frame, the segment and the GOT slot. -/
theorem base_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).base 0 = r.c.R - 8#64 ∧ (B.envAt k g d).base 1 = r.c.sa ∧
      (B.envAt k g d).base 2 = gotAddr "malloc" := by
  simp [Env.base, regions_gh (k := k) hrs hg]

theorem gE_gh (P : r.Pre) (x : Nat → BitVec 64) : r.Gh (r.gE x) where
  base := by
    show fixedG r.m 8 17 = _
    simp [fixedG, P.mid.rsp]
  sa := rfl
  got := rfl
  pc := rfl

theorem gE_fixed (x : Nat → BitVec 64) : Fixed r.m 8 (r.gE x) where
  regs q := by
    have : q.idx < 18 := by cases q <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg r.m 8 q
  ret := by simp [gE, fixedG]
  base := by simp [gE, fixedG]

end RC

/-! ## `malloc`'s GOT slot -/

/-- A region apart from the runtime's GOT slots is apart from `malloc`'s. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hn : 0 < n) (hg : GotApart a n)
    (hgnw : NoWrap (gotAddr "malloc") 8) : Apart a n (gotAddr "malloc") 8 :=
  apart_of_bytes (x := (a, n)) (b := (gotAddr "malloc", 8)) hnw hgnw hn (Nat.succ_pos 7)
    fun p hp hq ↦ by
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hgnw).1 hq).1
        ((inRange_toNat hgnw).1 hq).2
      exact hg "malloc" (by simp [runtimeSyms]) i hi hp

omit [Host] in
theorem malloc_mem : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]

namespace RC

/-- **`malloc`'s GOT slot**: its word, data memory not wrapping, apart from the frame and the
segment, not the callees' outer memory. -/
theorem got_facts (P : r.Pre) :
    WordAt r.m.dmem (gotAddr "malloc") 8 (Kraken.label! "malloc").toBitVec.toNat ∧
      NoWrap (gotAddr "malloc") 8 ∧ Apart (r.c.R - 8#64) 2808 (gotAddr "malloc") 8 ∧
      Apart r.c.sa 272 (gotAddr "malloc") 8 ∧
      ∀ i < 8, ¬ r.O (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  have hgs := P.on.rt.2.2.2.2.1
  obtain ⟨hw, hnw, hown⟩ := hgs.1 _ malloc_mem
  have H := P.on.held
  have hdisj := H.disj
  refine ⟨hw, hnw, apart_got P.fr.noWrap (by decide) P.fr.got hnw,
    apart_got (hdisj.1 _ List.mem_cons_self) (by decide) (H.got _ List.mem_cons_self) hnw,
    fun i hi ho ↦ ?_⟩
  -- A region of the machine `GotApart`.
  have greg : ∀ x ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh r.s.mem.g,
      ¬ InRange x.1 x.2 (gotAddr "malloc" + BitVec.ofNat 64 i) := fun x hx ↦
    H.got x hx "malloc" malloc_mem i hi
  rcases ho with (h | h | ⟨b, hb, hin⟩ | ⟨kc, hkc, -, hin⟩ | h | ⟨x, hx, b, hb, hin⟩) |
    ⟨b, hb, hin⟩
  · exact hown i hi h
  · -- the callees' window, off the GOT slots
    refine P.on.rt.2.2.2.2.2 "malloc" malloc_mem i hi ?_
    have e : r.c.R - 8#64 - BitVec.ofNat 64 r.c.S = rspOf r.m - BitVec.ofNat 64 (r.c.S + 8) := by
      rw [P.mid.rsp, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
    have h' : InRange (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) r.c.S _ := h
    unfold scratchRet InRange at *
    rw [← e]
    omega
  · exact greg b (mem_segRegions hb) hin
  · have hj : kc / pageCells < r.c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
    have hpm : (r.c.pg (kc / pageCells), cellBytes * pageCells) ∈
        segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh r.s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
    exact greg _ hpm (inRange_of_off (hdisj.1 _ hpm) (o := cellBytes * (kc % pageCells))
      (k := cellBytes) (by
        have := Nat.mod_lt kc (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin)
  · exact H.table.2.2.2.1 "malloc" malloc_mem i hi h
  · have hx' : r.tb = some x := hx
    exact hgs.2.1 b (SegHeld.table_live (hx' ▸ H) hb) "malloc" malloc_mem i hi hin
  · exact hgs.2.1 b (P.rows.live b hb).1 "malloc" malloc_mem i hi hin

/-! ## The frame and the segment -/

/-- No byte of a region apart from the rows' blocks is one of theirs. -/
theorem not_rows (P : r.Pre) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : ∀ b ∈ rowBlocks r.c.rs, Apart b.1 b.2 a n) :
    ∀ i < n, ¬ InRegions (rowBlocks r.c.rs) (a + BitVec.ofNat 64 i) := fun _ hi ⟨b, hb, hin⟩ ↦
  not_inRange_of_apart' (P.rows.live b hb).2.2 hnw (hap b hb) hin (inRange_off0 hi)

/-- The frame is not the callees' outer memory. -/
theorem out_frame (P : r.Pre) : ∀ i < 2808, ¬ r.O (r.c.R - 8#64 + BitVec.ofNat 64 i) :=
  fun i hi ho ↦ ho.elim (FrameAddress.out_frame P.hf i hi)
    (not_rows P P.fr.noWrap P.rows.frame i hi)

/-- The segment is not the callees' outer memory. -/
theorem out_seg (P : r.Pre) : ∀ i < 272, ¬ r.O (r.c.sa + BitVec.ofNat 64 i) :=
  fun i hi ho ↦ ho.elim (FrameAddress.out_seg P.hf i hi)
    (not_rows P (P.on.held.disj.1 _ List.mem_cons_self)
      (fun b hb ↦ P.off.seg b hb _ List.mem_cons_self) i hi)

/-- **A word of the frame outside `fw`** at the handler's entry, kept at the piece's entry. -/
theorem kept_word (P : r.Pre) {o n v : Nat} (hon : o + n ≤ 2800)
    (hfw : ∀ i < n, ¬ r.fw (r.c.R + BitVec.ofNat 64 (o + i)))
    (h : WordAt r.c.m0.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    have e : r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = r.c.R + BitVec.ofNat 64 (o + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    exact P.mid.keep _ ((Arith.frame_range P.op.toHFrame (o := o + i) (k := 1) (by decide)
      (by omega)).2.2 _ (by
        have := inRange_off0 (b := r.c.R + BitVec.ofNat 64 (o + i)) (n := 1) (i := 0) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)) (hfw i hi)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
