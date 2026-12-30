module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the cuts' frame

The piece runs its cuts (`Put.Cuts`) as `At2` over its own entry `m` (`PutPre`), with `fsz = 8`
(ghost 17 is `R - 8`). `Mid`'s step at `m` has witnesses (the runtime `σ1`, the tables `h1`,
`TABLE` `tb1`); with them, `m` is a handler's context (`pctx`) with `HFrame`, so `FrameAddress`'s
outer memory `Out` and its lemmas serve.

- `PCtx`, `PPre`: the piece's entry and its facts (`PutPre` and `Mid`'s step's witnesses);
- `gE`, `Gh`: the entry's ghosts (the value's lanes, `c`, the segment's words), what every cut
  keeps;
- the model along the cuts: `s0` (after `ensure`), `cx`, `s1` (the slot's cell and machine), `s2`
  (the cell stored), `s3` (the event pushed if not own), then `put`;
- `Stepped`: the machine at a cut, a `SegStep` from the entry to the cut's model, writing only the
  callees' stack and the piece's frame bytes (`WP`); `PF` the facts every cut has, and each cut's
  own (`PE` … `PX`);
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A `put` piece's entry** (this piece's, or `MUL`'s back-solve's): the handler's context `c`,
the op, `Mid`'s cell `ac`, the cell `t` put, the machine `s`, the value `v`, the entry's machine `m`; `Mid`'s step's runtime `σ1`, tables `h1`, `TABLE` `tb1`. -/
structure PCtx where
  c : OpCtx
  isXor : Bool
  /-- `Mid`'s cell, the op's `c`. -/
  ac : Nat
  /-- The cell `put` writes (for `put_counted`, `ac`). -/
  t : Nat
  s : SegMem GPow
  v : E
  m : MachineData
  σ1 : RtState
  h1 : SegHdrs
  tb1 : Option GPowHdr

/-- The piece's handler context: `c`'s, the machine `s` on its segment at `m` in the runtime `σ1`,
the tables `h1`, `TABLE` `tb1`. -/
def pctx (X : PCtx) : HCtx :=
  { X.c.toHCtx with σ := X.σ1, h := X.h1, s := X.s, tb := X.tb1, m0 := X.m }

/-- **A `put` piece's entry facts**: `Mid` and its step with the witnesses `X`. -/
structure PPre [Kraken.Labels] (X : PCtx) : Prop where
  mid : Mid X.c X.isXor X.ac X.s X.m
  step : SegStep X.c.rt (X.c.S + 8) X.c.σ X.c.sa X.c.h X.c.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh
    X.c.tb X.c.W X.σ1 X.h1 X.s X.tb1 X.c.m0 X.m
  rows : RowsAt X.σ1 X.m.dmem X.c.R X.s.seg X.c.rs
  on : SegOn X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1 X.m
  frame : FrameOk X.σ1 X.m.dmem X.c.R X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
  lk : ∀ l ∈ lookupLabels, OffTable X.tb1 [(addrOf l, 16)]
  rowsOff : RowsOff X.c X.h1 X.s X.tb1

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; the segment; the value's lanes,
`ac`; the segment's own ranges, `used`, the page table and its length. -/
def gE [Kraken.Labels] (X : PCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG X.m 8 j
  else if j = 20 then X.c.sa
  else if j = 30 then X.v.c0.lane.toBitVec else if j = 31 then X.v.c1.lane.toBitVec
  else if j = 32 then X.v.c2.lane.toBitVec else if j = 33 then BitVec.ofNat 64 X.t
  else if j = 40 then BitVec.ofNat 64 X.s.seg.own.1.1
  else if j = 41 then BitVec.ofNat 64 X.s.seg.own.1.2
  else if j = 42 then BitVec.ofNat 64 X.s.seg.own.2.1
  else if j = 43 then BitVec.ofNat 64 X.s.seg.own.2.2
  else if j = 44 then BitVec.ofNat 64 X.s.seg.used
  else if j = 45 then X.c.pgt else if j = 46 then BitVec.ofNat 64 X.c.n else 0

/-- **The ghosts every cut keeps.** -/
structure Gh (X : PCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = X.c.R - 8#64
  sa : g 20 = X.c.sa
  v0 : g 30 = X.v.c0.lane.toBitVec
  v1 : g 31 = X.v.c1.lane.toBitVec
  v2 : g 32 = X.v.c2.lane.toBitVec
  t : g 33 = BitVec.ofNat 64 X.t
  own0 : g 40 = BitVec.ofNat 64 X.s.seg.own.1.1
  own1 : g 41 = BitVec.ofNat 64 X.s.seg.own.1.2
  own2 : g 42 = BitVec.ofNat 64 X.s.seg.own.2.1
  own3 : g 43 = BitVec.ofNat 64 X.s.seg.own.2.2
  used : g 44 = BitVec.ofNat 64 X.s.seg.used
  pgt : g 45 = X.c.pgt
  n : g 46 = BitVec.ofNat 64 X.c.n

/-- The ghosts `Gh` names. -/
def keptGh : List Nat := [17, 20, 30, 31, 32, 33, 40, 41, 42, 43, 44, 45, 46]

/-! ## The model along the cuts -/

/-- After `ensure(c)`. -/
def s0 (X : PCtx) : SegMem GPow := X.s.ensure X.t

/-- The slot's cell. -/
def cx (X : PCtx) : Cell := ((s0 X).slot X.t).1

/-- The machine after the slot. -/
def s1 (X : PCtx) : SegMem GPow := ((s0 X).slot X.t).2

/-- The cell `store` writes: the value, written. -/
def newCell (X : PCtx) : Cell := { cx X with word := X.v, state := .written }

/-- The cell stored. -/
def s2 (X : PCtx) : SegMem GPow := (s1 X).setSlot X.t (newCell X)

/-- The event `Put` pushed if the cell is not own. -/
def s3 (X : PCtx) : SegMem GPow :=
  if X.s.own X.t then s2 X else (s2 X).event (.put X.t X.v)

/-! ## The facts at the cuts -/

/-- RBP's low byte, the not-own flag: `0` for an own cell, `1` for any other. -/
def Flag (X : PCtx) (g : Nat → BitVec 64) : Prop :=
  (g 34).setWidth 8 = if X.s.own X.t then 0#8 else 1#8

/-- What a `put` piece itself writes: the callees' stack and the 8 bytes at `R` (`scratchRet`,
which holds a callee's return slot at `R - 8`), the return slot, the frame's ranges `fr`
(`(off, len)` from `R`). -/
def WP (X : PCtx) (fr : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  scratchRet X.m (X.c.S + 8) p ∨ InRange (X.c.R - 8#64) 8 p ∨
    ∃ q ∈ fr, InRange (X.c.R + BitVec.ofNat 64 q.1) q.2 p

/-- This piece's frame ranges: the value's copies at `32(%rsp)` and `2048`. -/
def putFr : List (Nat × Nat) := [(32, 16), (2048, 24)]

/-- **The machine at `d` stepped from the entry to `s'`**, in tables `h2` with `Q h2`. -/
def Stepped [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow)
    (Q : SegHdrs → Prop) (d : MachineData) : Prop :=
  ∃ σ2 h2 tb2, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n
    X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d ∧ Q h2

/-- **The facts at every cut**: the ghosts, the direction flag clear, the machine stepped to `s'`
with `Q`. -/
def PF [Kraken.Labels] (X : PCtx) (s' : SegMem GPow) (Q : SegHdrs → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Gh X g ∧ d.df = false ∧ Stepped X putFr s' Q d

/-- **Where the slot's cell lies**, at `a`: an own cell at its page's place; any other in the
overlay's full bucket `i` of the tables `h2` (where `Segment::over` returns it), its key `c`. -/
def SlotPlace (X : PCtx) (h2 : SegHdrs) (a : BitVec 64) : Prop :=
  (X.s.own X.t = true ∧ a = cellAddr X.c.pg X.t ∧ X.t < pageCells * X.c.n) ∨
    (X.s.own X.t = false ∧ ∃ i ≤ h2.x.over.mask, (h2.x.over.ctrl i).toNat < 0x80 ∧
      h2.x.over.key i = X.t ∧ a = bucketAt h2.x.overCtrl i + 8#64)

/-- At `entry` (9167): the entry's machine. -/
def PE [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X X.s fun _ ↦ True

/-- At `ens` (9178): `ensure` done. -/
def PN [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X (s0 X) fun _ ↦ True

/-- At `pgSlot` (9204): an own cell, its page one of the `n`; the page table's slot (ghost 21),
the cell's offset in its page (ghost 36), the page's index (ghost 37); the not-own flag. -/
def PP [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X (s0 X) (fun _ ↦ X.s.own X.t = true ∧ X.t / pageCells < X.c.n ∧
    g 21 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) ∧
    g 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
    g 37 = BitVec.ofNat 64 (X.t / pageCells) ∧ Flag X g) g

/-- At `cell` (9209): the slot's cell at ghost 22, where it lies; the not-own flag. -/
def PC [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF X (s1 X) (fun h2 ↦ CellAt d.dmem (g 22) (cx X) ∧ SlotPlace X h2 (g 22) ∧ Flag X g) g d

/-- At `stored` (9232): the cell was not written; its old state (ghost 48); the flag. -/
def PT [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ Flag X g) g

/-- At `grow` (9241): not own; the old state; the events' length (ghost 38) below the capacity. -/
def PG [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X (s2 X) (fun h2 ↦ X.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat) g

/-- At `evSlot` (9246): as at `grow`, the events' pointer (ghost 39), the new event's place
(ghost 23). -/
def PV [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X (s2 X) (fun h2 ↦ X.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr ∧
    g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) g

/-- At `linked` (9254): the event pushed if not own; the old state. -/
def PL [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state)) g

/-- At `afterSpread` (9553) and `exit` (9257): `put` done. -/
def PX [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X (X.s.put X.t X.v) fun _ ↦ True

/-- **At cut `B` under `P`**, for some ghosts. -/
def AtP [Host] (k : Nat) (X : PCtx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ g, At2 k X.m 8 (Out (pctx X)) NoH B P g st

end

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **A `put` piece's entry facts** from `Mid`, the cell `t` and the value `v` any. -/
theorem exists_ppre {c : OpCtx} {isXor : Bool} {ac t : Nat} {s : SegMem GPow} {v : E}
    {m : MachineData} (hM : Mid c isXor ac s m) :
    ∃ σ1 h1 tb1, PPre ⟨c, isXor, ac, t, s, v, m, σ1, h1, tb1⟩ := by
  obtain ⟨σ1, h1, tb1, hs, hr, hon, hf, hlk, hro⟩ := hM.step
  exact ⟨σ1, h1, tb1, hM, hs, hr, hon, hf, hlk, hro⟩

/-- **The entry is a handler's frame**: its context `pctx`, on its segment. -/
theorem hframe (H : PPre X) : HFrame (pctx X) where
  rsp := H.mid.rsp
  on := H.on
  align := H.mid.align
  frame := H.frame
  lookupsOff := H.lk
  ownPaged := ownPaged_of_own H.mid.ownPaged H.mid.own

/-- The regions of a cut over `rs`, then `rest`. -/
theorem regions_rs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = (g 17, 2808) :: (g 20, 272) :: rest.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The bases of the frame and the segment. -/
theorem base_rs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 20 := by
  simp [Env.base, regions_rs (k := k) hrs]

/-- **The entry's ghosts are kept ghosts**: ghost 17 is `R - 8`. -/
theorem gE_base (H : PPre X) : Gh X (gE X) where
  base := by
    show fixedG X.m 8 17 = _
    simp only [fixedG, show (17 : Nat) ≠ 16 by decide, ↓reduceIte]
    rw [H.mid.rsp]
  sa := rfl
  v0 := rfl
  v1 := rfl
  v2 := rfl
  t := rfl
  own0 := rfl
  own1 := rfl
  own2 := rfl
  own3 := rfl
  used := rfl
  pgt := rfl
  n := rfl

theorem gE_fixed : Fixed X.m 8 (gE X) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg X.m 8 r
  ret := by simp [gE, fixedG]
  base := by
    show fixedG X.m 8 17 + _ = _
    simp [fixedG]

/-- The frame's region and the segment's: mapped, not wrapping, apart. -/
theorem fs_ok (H : PPre X) {d : DataMem} (hmF : Mapped d (X.c.R - 8#64) 2808)
    (hmS : Mapped d X.c.sa 272) :
    (Mapped d (X.c.R - 8#64) 2808 ∧ NoWrap (X.c.R - 8#64) 2808) ∧
      (Mapped d X.c.sa 272 ∧ NoWrap X.c.sa 272) ∧ Apart (X.c.R - 8#64) 2808 X.c.sa 272 :=
  ⟨⟨hmF, H.frame.noWrap⟩, ⟨hmS, H.on.held.disj.1 _ List.mem_cons_self⟩,
    H.frame.seg _ List.mem_cons_self⟩

/-- **A cut over the frame and the segment alone is well formed**, at memory where both are
mapped. -/
theorem wf_rs (H : PPre X) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (hg : Gh X g)
    {d : MachineData} (hmF : Mapped d.dmem (X.c.R - 8#64) 2808) (hmS : Mapped d.dmem X.c.sa 272) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil]) (g := g)
    (d := d)
  rw [hg.base, hg.sa] at hreg
  obtain ⟨hF, hS, hap⟩ := fs_ok H hmF hmS
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨hF, hS, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> interval_cases r' <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hap | exact hap.symm

/-- **The alignment facts**: the frame's `40` and `2056` (`32(%rsp)`, `2048(%rsp)`) are
16-aligned. -/
theorem bounds_ok (hal : X.c.R.toNat % 16 = 0) {env : Env} (hb : env.base 0 = X.c.R - 8#64) :
    ∀ q ∈ frameAligned, (q.1.eval env).toNat < q.2 := by
  -- `R + o` is 16-aligned for `o` a multiple of 16: `2^64` is one.
  have al : ∀ o : Nat, o % 16 = 0 → (X.c.R + BitVec.ofNat 64 o).toNat % 2 ^ 4 = 0 := by
    intro o ho
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
    omega
  intro q hq
  simp only [frameAligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show X.c.R - 8#64 + BitVec.ofInt 64 ((40 : Nat) : Int) = X.c.R + BitVec.ofNat 64 32 by
        rw [show BitVec.ofInt 64 ((40 : Nat) : Int) = 8#64 + BitVec.ofNat 64 32 from rfl]; ring,
      al 32 rfl]
    decide
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show X.c.R - 8#64 + BitVec.ofInt 64 ((2056 : Nat) : Int) = X.c.R + BitVec.ofNat 64 2048 by
        rw [show BitVec.ofInt 64 ((2056 : Nat) : Int) = 8#64 + BitVec.ofNat 64 2048 from rfl]; ring,
      al 2048 rfl]
    decide

/-- **The machine at its own state is stepped to itself.** -/
theorem stepped_refl (H : PPre X) {fr : List (Nat × Nat)} : Stepped X fr X.s (fun _ ↦ True) X.m :=
  ⟨X.σ1, X.h1, X.tb1, SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1
    H.on.rt.2.2.2.2.1 H.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) H.on.held rfl (fun _ h ↦ h.elim), trivial⟩

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : PPre X) (hv : ValRegs X.m X.v) (hrsi : (reg X.m .rsi).toNat = X.ac)
    (ht : X.t = X.ac) : Match (entry.envAt k (gE X) X.m) entry.S X.m := by
  have hg := gE_base H
  have M := H.mid
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := entry) (rest := []) rfl (g := gE X) (d := X.m)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have hac32 : X.ac < 2 ^ 64 := by have := M.acLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · simp only [entry, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf X.m = (entry.envAt k _ X.m).base 0 + BitVec.ofInt 64 8
      rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.m.regs.get64 .rsi = gE X 33
      rw [hg.t, ht]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hac32]
      exact hrsi
    · show X.m.regs.get64 .r14 = gE X 32
      rw [hg.v2]
      exact hv.2.2.2
    · exact (gE_fixed.regs .r15).symm
  · simp only [entry, mkCut, frameWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.m.dmem.get? ((entry.envAt k _ X.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ X.m)) i)
    rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
      show ((entry.envAt k _ X.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.acW48)
        (by show (gE X 33).toNat = _; rw [hg.t, ht]
            exact toNat_ofNat_of_wordAt M.acW48 le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.acW)
        (by show (gE X 33).toNat = _; rw [hg.t, ht]
            exact toNat_ofNat_of_wordAt M.acW le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.used
        (by show (gE X 44).toNat = _; rw [hg.used]
            exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gE X 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gE X 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gE X 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gE X 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1
        (by show (gE X 45).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gE X 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
  · simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    intro j hj
    show lane64 (X.m.zmms.get512 .mm1) j = (vlaneAt [.var 30, .var 31] j).eval _
    obtain ⟨l0, l1, l2, -⟩ := hv
    rcases j with _ | _ | j
    · rw [l0]; exact hg.v0.symm
    · rw [l1]; exact hg.v1.symm
    · have hb : AvxWidth.W512.bits = 512 := rfl
      rw [hb] at hj
      rw [l2 (j + 2) (by omega) (by omega)]; rfl
  · exact bounds_ok M.align b0 p hp

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (H : PPre X) (hv : ValRegs X.m X.v) (hrsi : (reg X.m .rsi).toNat = X.ac)
    (ht : X.t = X.ac) :
    At2 k X.m 8 (Out (pctx X)) NoH entry (PE X) (gE X) ⟨X.m, Host.addrOf (k + 9167)⟩ where
  pc := rfl
  fixed := gE_fixed
  wf := wf_rs H rfl (gE_base H) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := entry_match H hv hrsi ht
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) (rest := []) rfl (g := gE X) (d := X.m)
    have hg := gE_base H
    rw [hg.base, hg.sa] at hreg
    have hr' : (entry.envAt k (gE X) X.m).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame (hframe H)
    · exact out_seg (hframe H)
  born r hr := by cases hr
  p := ⟨gE_base H, H.mid.df, stepped_refl H⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
