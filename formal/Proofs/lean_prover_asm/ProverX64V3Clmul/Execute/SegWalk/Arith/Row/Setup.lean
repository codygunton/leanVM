module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the cuts' frame

The piece runs its cuts (`Row.Cuts`) as `At2` over its own entry `m` (`RowPre`), with `fsz = 8`
(ghost 17 is `R - 8`). Its context `RC` is the handler's, the cell `ac`, the machine `s` at `m`
in the runtime `σ`, the tables `h` and `TABLE` `tb` (`Mid`'s witnesses, `RC.Pre`).

The callees' outer memory `RC.O` is `FrameAddress.Out` of the piece's context (the runtime's
memory, the callees' stack, the segment's blocks and own cells, `TABLE`) and the rows' blocks,
which the row's push writes; a born region's bytes are outer memory or unmapped at `m`
(`RC.OutU`, the heap part).

- `Gh`, `gE`: the ghosts every cut keeps (the frame, the segment, `malloc`'s GOT slot, `ac`, the
  tag, the pc), the entry's;
- `got_facts`: `malloc`'s GOT slot, its word, its place;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg not_out below_of_window)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (pctx hframe)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The piece's context**: the handler's, the cell `ac`, the machine `s` at the piece's entry `m`
in the runtime `σ`, the tables `h` and `TABLE` `tb`. -/
structure RC where
  c : OpCtx
  isXor : Bool
  ac : Nat
  s : SegMem GPow
  m : MachineData
  σ : RtState
  h : SegHdrs
  tb : Option GPowHdr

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

/-- **The piece's precondition**: `RowPre` at `m`, `Mid`'s witnesses `σ`, `h`, `tb`, and the
handler's entry. -/
structure Pre [Kraken.Labels] (r : RC) : Prop where
  op : OpPre r.c
  pre : RowPre r.c r.isXor r.ac r.s r.m
  step : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
    r.c.tb r.c.W r.σ r.h r.s r.tb r.c.m0 r.m
  rows : RowsAt r.σ r.m.dmem r.c.R r.s.seg r.c.rs
  on : SegOn r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.m
  fr : FrameOk r.σ r.m.dmem r.c.R r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
  lk : ∀ l ∈ lookupLabels, OffTable r.tb [(addrOf l, 16)]
  off : RowsOff r.c r.h r.s r.tb

/-- **The ghosts every cut keeps**: the frame, the segment, `malloc`'s GOT slot, the cell, the
tag, the pc. -/
structure Gh [Kraken.Labels] (r : RC) (g : Nat → BitVec 64) : Prop where
  base : g 17 = r.c.R - 8#64
  sa : g 20 = r.c.sa
  got : g 27 = gotAddr "malloc"
  ac : g 30 = BitVec.ofNat 64 r.ac
  tag : g 32 = BitVec.ofNat 64 (tagOf r.isXor)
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
cell, the tag, the pc. -/
def gE [Kraken.Labels] (r : RC) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG r.m 8 j
  else if j = 20 then r.c.sa else if j = 27 then gotAddr "malloc"
  else if j = 30 then BitVec.ofNat 64 r.ac else if j = 32 then BitVec.ofNat 64 (tagOf r.isXor)
  else if j = 33 then BitVec.ofNat 64 r.c.pc else 0

end RC

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- The piece's entry is a handler's frame. -/
theorem Pre.hf (P : r.Pre) : HFrame r.ctx := hframe P.pre.toMid P.on P.fr P.lk

/-- **`RowPre` gives the piece's precondition**, `Mid`'s witnesses. -/
theorem Pre.of {c : OpCtx} {isXor : Bool} {ac : Nat} {s : SegMem GPow} {m : MachineData}
    (H : OpPre c) (M : RowPre c isXor ac s m) :
    ∃ σ h tb, Pre ⟨c, isXor, ac, s, m, σ, h, tb⟩ := by
  obtain ⟨σ, h, tb, hs, hr, hon, hfr, hlk, hoff⟩ := M.step
  exact ⟨σ, h, tb, H, M, hs, hr, hon, hfr, hlk, hoff⟩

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

theorem gE_gh (P : r.Pre) : r.Gh r.gE where
  base := by
    show fixedG r.m 8 17 = _
    simp [fixedG, P.pre.rsp]
  sa := rfl
  got := rfl
  ac := rfl
  tag := rfl
  pc := rfl

theorem gE_fixed : Fixed r.m 8 r.gE where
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
      rw [P.pre.rsp, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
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

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
