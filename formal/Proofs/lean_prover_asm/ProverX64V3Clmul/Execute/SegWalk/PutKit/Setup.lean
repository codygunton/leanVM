module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Call
import Mathlib.Tactic.IntervalCases

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): the piece's frame

`walk::<Segment>` inlines `Machine::put` (`segments.rs:651`) in its hint handlers and opcode
handlers, each copy with its own registers and block order. `Arith/Put/` proves `Xor`/`Mul`'s copy
over the arith handler's state. This kit states one copy's piece over any handler: its context
`PCtx` is a handler context `d` whose entry `d.m0` is the piece's entry (the machine `d.s` on the
segment there, in the runtime `d.σ`, the tables `d.h`, `TABLE` `d.tb`), the cell `t` and the word
`v` it puts. A handler chains the piece's step to its own (`SegStep.trans`).

The cuts of a copy share a convention: region 0 the frame from `R - 8` (ghost 17), region 1 the
segment (ghost 20); the ghosts `30`, `31`, `32` the word's lanes, `33` the cell, `34` the not-own
flag, `36`, `37` the cell's offset in its page and the page's index, `38`, `39` the events' length
and pointer, `40` to `43` the own ranges, `44` `used`, `45`, `46` the page table and its length,
`47` `used` after `ensure`, `48` the old state; `21`, `22`, `23` the page's slot, the cell, the new
event (region 2).

- `PCtx`, `gE`, `Gh`: the piece's entry, its ghosts, what every cut keeps;
- the model along the cuts: `s0` (after `ensure`), `cx`, `s1` (the slot's cell and machine), `s2`
  (stored), `s3` (the event pushed if not own), then `put`;
- `Stepped`, `PF`, `SlotPlace`, `Flag`, and each cut's facts (`PN` … `PX`), as `Arith/Put/`'s;
  `PPb`, `PCb` the slot's over any machine `b` (an `observe`'s too);
- the entry: `gE_gh`, `gE_fixed`, `wf_rs`, `stepped_refl`, `bounds_ok` (a copy's 16-aligned
  frame words).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A `put` piece's entry**: the handler context `d` at the piece's entry `d.m0`, the cell `t`,
the word `v`; the copy's own ghosts `ex` (numbers from `50`, a loop's counters), which every cut
keeps as `Gh` does the kit's. -/
structure PCtx where
  d : HCtx
  t : Nat
  v : E
  ex : List (Nat × BitVec 64) := []

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- **The entry's ghosts**: the fixed ones of `d.m0` with `fsz = 8`; the segment; the word's
lanes, the cell; the own ranges, `used`, the page table and its length. -/
def gE [Kraken.Labels] (X : PCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG X.d.m0 8 j
  else if j = 20 then X.d.sa
  else if j = 30 then X.v.c0.lane.toBitVec else if j = 31 then X.v.c1.lane.toBitVec
  else if j = 32 then X.v.c2.lane.toBitVec else if j = 33 then BitVec.ofNat 64 X.t
  else if j = 40 then BitVec.ofNat 64 X.d.s.seg.own.1.1
  else if j = 41 then BitVec.ofNat 64 X.d.s.seg.own.1.2
  else if j = 42 then BitVec.ofNat 64 X.d.s.seg.own.2.1
  else if j = 43 then BitVec.ofNat 64 X.d.s.seg.own.2.2
  else if j = 44 then BitVec.ofNat 64 X.d.s.seg.used
  else if j = 45 then X.d.pgt else if j = 46 then BitVec.ofNat 64 X.d.n
  else (X.ex.lookup j).getD 0

/-- **The ghosts every cut keeps.** -/
structure Gh (X : PCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = X.d.R - 8#64
  sa : g 20 = X.d.sa
  v0 : g 30 = X.v.c0.lane.toBitVec
  v1 : g 31 = X.v.c1.lane.toBitVec
  v2 : g 32 = X.v.c2.lane.toBitVec
  t : g 33 = BitVec.ofNat 64 X.t
  own0 : g 40 = BitVec.ofNat 64 X.d.s.seg.own.1.1
  own1 : g 41 = BitVec.ofNat 64 X.d.s.seg.own.1.2
  own2 : g 42 = BitVec.ofNat 64 X.d.s.seg.own.2.1
  own3 : g 43 = BitVec.ofNat 64 X.d.s.seg.own.2.2
  used : g 44 = BitVec.ofNat 64 X.d.s.seg.used
  pgt : g 45 = X.d.pgt
  n : g 46 = BitVec.ofNat 64 X.d.n
  ex : ∀ p ∈ X.ex, g p.1 = p.2

/-- The kit's ghosts `Gh` names. -/
def keptGh : List Nat := [17, 20, 30, 31, 32, 33, 40, 41, 42, 43, 44, 45, 46]

/-- The copy's own ghosts are numbered from `50`, each once. -/
def ExOk (X : PCtx) : Prop := ∀ p ∈ X.ex, 50 ≤ p.1 ∧ X.ex.lookup p.1 = some p.2

/-! ## The model along the cuts -/

/-- After `ensure(t)`. -/
def s0 (X : PCtx) : SegMem GPow := X.d.s.ensure X.t

/-- The slot's cell. -/
def cx (X : PCtx) : Cell := ((s0 X).slot X.t).1

/-- The machine after the slot. -/
def s1 (X : PCtx) : SegMem GPow := ((s0 X).slot X.t).2

/-- The cell `store` writes: the word, written. -/
def newCell (X : PCtx) : Cell := { cx X with word := X.v, state := .written }

/-- The cell stored. -/
def s2 (X : PCtx) : SegMem GPow := (s1 X).setSlot X.t (newCell X)

/-- The event `Put` pushed if the cell is not own. -/
def s3 (X : PCtx) : SegMem GPow :=
  if X.d.s.own X.t then s2 X else (s2 X).event (.put X.t X.v)

/-! ## The facts at the cuts -/

/-- The not-own flag's low byte (ghost 34): `0` for an own cell, `1` for any other. -/
def Flag (X : PCtx) (g : Nat → BitVec 64) : Prop :=
  (g 34).setWidth 8 = if X.d.s.own X.t then 0#8 else 1#8

/-- What a `put` piece itself writes: the callees' stack and the 8 bytes at `R` (`scratchRet`),
the return slot, the frame's ranges `fr` (`(off, len)` from `R`). -/
def WP (X : PCtx) (fr : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  scratchRet X.d.m0 (X.d.S + 8) p ∨ InRange (X.d.R - 8#64) 8 p ∨
    ∃ q ∈ fr, InRange (X.d.R + BitVec.ofNat 64 q.1) q.2 p

/-- **The machine at `m` stepped from the entry to `s'`**, in tables `h2` with `Q h2`. -/
def Stepped [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow)
    (Q : SegHdrs → Prop) (m : MachineData) : Prop :=
  ∃ σ2 h2 tb2, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n
    X.d.gh X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 m ∧ Q h2

/-- **The facts at every cut**: the ghosts, the direction flag clear, the machine stepped to `s'`
with `Q`. -/
def PF [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (Q : SegHdrs → Prop)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Gh X g ∧ m.df = false ∧ Stepped X fr s' Q m

/-- **Where the slot's cell lies**, at `a`: an own cell at its page's place; any other in the
overlay's full bucket `i` of the tables `h2`, its key `t`. -/
def SlotPlace (X : PCtx) (h2 : SegHdrs) (a : BitVec 64) : Prop :=
  (X.d.s.own X.t = true ∧ a = cellAddr X.d.pg X.t ∧ X.t < pageCells * X.d.n) ∨
    (X.d.s.own X.t = false ∧ ∃ i ≤ h2.x.over.mask, (h2.x.over.ctrl i).toNat < 0x80 ∧
      h2.x.over.key i = X.t ∧ a = bucketAt h2.x.overCtrl i + 8#64)

/-- After `ensure`. -/
def PN [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) :
    (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr (s0 X) fun _ ↦ True

/-- At the page's slot, the machine at `b` (`s0 X` in a `put`, `X.d.s` in an `observe`): an own
cell, its page one of the `n`; the slot (ghost 21), the cell's offset in its page (ghost 36), the
page's index (ghost 37); the not-own flag. -/
def PPb [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (b : SegMem GPow)
    (g : Nat → BitVec 64) : MachineData → Prop :=
  PF X fr b (fun _ ↦ X.d.s.own X.t = true ∧ X.t / pageCells < X.d.n ∧
    g 21 = X.d.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) ∧
    g 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
    g 37 = BitVec.ofNat 64 (X.t / pageCells) ∧ Flag X g) g

/-- At the page's slot after `ensure`. -/
def PP [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64) :
    MachineData → Prop :=
  PPb X fr (s0 X) g

/-- At the cell, the machine at `b`: `b`'s slot's cell at ghost 22, where it lies; the not-own
flag; the machine after the slot. -/
def PCb [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (b : SegMem GPow)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr (b.slot X.t).2 (fun h2 ↦ CellAt m.dmem (g 22) (b.slot X.t).1 ∧ SlotPlace X h2 (g 22) ∧
    Flag X g) g m

/-- At the cell after `ensure`. -/
def PC [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PCb X fr (s0 X) g m

/-- The cell stored: it was not written; its old state (ghost 48); the flag. -/
def PT [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64) :
    MachineData → Prop :=
  PF X fr (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ Flag X g) g

/-- The events' `Vec` with room: not own; the old state; the length (ghost 38) below the
capacity. -/
def PG [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64) :
    MachineData → Prop :=
  PF X fr (s2 X) (fun h2 ↦ X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat) g

/-- The new event's slot: as `PG`, the events' pointer (ghost 39), the event's place (ghost
23). -/
def PV [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64) :
    MachineData → Prop :=
  PF X fr (s2 X) (fun h2 ↦ X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr ∧
    g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) g

/-- The old state's test: the event pushed if not own; the old state. -/
def PL [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64) :
    MachineData → Prop :=
  PF X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state)) g

/-- `put` done. -/
def PX [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) :
    (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr (X.d.s.put X.t X.v) fun _ ↦ True

/-- **At cut `B` under `P`**, for some ghosts. -/
def AtP [Host] (k : Nat) (X : PCtx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ g, At2 k X.d.m0 8 (Out X.d) NoH B P g st

/-- The 16-aligned frame words a cut states, offsets in region 0. -/
def aligned (os : List Nat) : List (Sym × Nat) := os.map fun o ↦ alignFactAt 0 o 16

end

public section

variable [Host] {k : Nat} {X : PCtx}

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
theorem gE_gh (H : HFrame X.d) (hex : ExOk X) : Gh X (gE X) where
  base := by
    show fixedG X.d.m0 8 17 = _
    simp only [fixedG, show (17 : Nat) ≠ 16 by decide, ↓reduceIte]
    rw [H.rsp]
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
  ex p hp := by
    obtain ⟨h50, hl⟩ := hex p hp
    unfold gE
    simp only [show ¬ p.1 < 18 by omega, show p.1 ≠ 20 by omega, show p.1 ≠ 30 by omega,
      show p.1 ≠ 31 by omega, show p.1 ≠ 32 by omega, show p.1 ≠ 33 by omega,
      show p.1 ≠ 40 by omega, show p.1 ≠ 41 by omega, show p.1 ≠ 42 by omega,
      show p.1 ≠ 43 by omega, show p.1 ≠ 44 by omega, show p.1 ≠ 45 by omega,
      show p.1 ≠ 46 by omega, ↓reduceIte, hl, Option.getD_some]

theorem gE_fixed : Fixed X.d.m0 8 (gE X) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg X.d.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    show fixedG X.d.m0 8 17 + _ = _
    simp [fixedG]

/-- The frame's region and the segment's: mapped, not wrapping, apart. -/
theorem fs_ok (H : HFrame X.d) {d : DataMem} (hmF : Mapped d (X.d.R - 8#64) 2808)
    (hmS : Mapped d X.d.sa 272) :
    (Mapped d (X.d.R - 8#64) 2808 ∧ NoWrap (X.d.R - 8#64) 2808) ∧
      (Mapped d X.d.sa 272 ∧ NoWrap X.d.sa 272) ∧ Apart (X.d.R - 8#64) 2808 X.d.sa 272 :=
  ⟨⟨hmF, H.frame.noWrap⟩, ⟨hmS, H.on.held.disj.1 _ List.mem_cons_self⟩,
    H.frame.seg _ List.mem_cons_self⟩

/-- **A cut over the frame and the segment alone is well formed**, at memory where both are
mapped. -/
theorem wf_rs (H : HFrame X.d) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (hg : Gh X g)
    {d : MachineData} (hmF : Mapped d.dmem (X.d.R - 8#64) 2808) (hmS : Mapped d.dmem X.d.sa 272) :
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

/-- **The alignment facts** of the frame's words at the offsets `os` of region 0 (`R - 8 + o`),
each `8` past a multiple of `16`. -/
theorem bounds_ok (hal : X.d.R.toNat % 16 = 0) {env : Env} (hb : env.base 0 = X.d.R - 8#64)
    {os : List Nat} (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0) :
    ∀ q ∈ aligned os, (q.1.eval env).toNat < q.2 := by
  -- `R + o` is 16-aligned for `o` a multiple of 16: `2^64` is one.
  have al : ∀ o : Nat, o % 16 = 0 → (X.d.R + BitVec.ofNat 64 o).toNat % 2 ^ 4 = 0 := by
    intro o ho
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
    omega
  intro q hq
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
  obtain ⟨h8, h16⟩ := hos o ho
  have e : X.d.R - 8#64 + BitVec.ofInt 64 (o : Int) = X.d.R + BitVec.ofNat 64 (o - 8) := by
    have : BitVec.ofInt 64 (o : Int) = 8#64 + BitVec.ofNat 64 (o - 8) := by
      rw [BitVec.ofInt_natCast, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, Nat.add_sub_cancel' h8]
    rw [this]; ring
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    e, al _ h16]
  decide

/-- **The machine at its own entry is stepped to itself.** -/
theorem stepped_refl (H : HFrame X.d) {fr : List (Nat × Nat)} :
    Stepped X fr X.d.s (fun _ ↦ True) X.d.m0 :=
  ⟨X.d.σ, X.d.h, X.d.tb, SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1
    H.on.rt.2.2.2.2.1 H.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) H.on.held rfl (fun _ h ↦ h.elim), trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
