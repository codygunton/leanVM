module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan

/-!
# An opcode handler's row piece (x86-64): `bump(c)`, its cuts and what holds at them

`walk::<Segment>` inlines `Machine::bump(c)` (`segments.rs:659`) in the handlers that push a row
(`Arith.Row`'s for `Xor`/`Mul`; `Set`'s, `Deref`'s), with the same code up to the registers it
picks and the order of its tests. On `RowKit`'s frame, for any op: the cuts are built by the `*Of` constructors from the instance's directives, registers and words; the
cell `c` is ghost `30` at every cut.

| cut | model | regions from 3 |
|---|---|---|
| `entryOf` | `s` | |
| `pageOf`, an own cell below the pages' count | `s1 = s.ensure c` | the page's pointer's slot (21, read-only) |
| `cellOf` | `s1` | the own cell (22) |
| `overOf`, after `Segment::over` | `sO`, `over`'s machine | the overlay cell (23, RAX) |
| `pendOf`, the pending count's room | `sC`, the overlay cell's count raised | |
| `pendSOf`, the pending count's store | `sC` | the count's slot (24) |
| `tagOf`, `bump(c)` done | `sB = (s.bump c).2` | |

An instance gives the page index `pidx` and the cell's offset `coff` as its code forms them
(`PageIdx`, `CellOff`), and its walks' checks (`EdgeChk`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Kraken.Labels]

/-- **`pidx` is the page index** `c / 2^16` of the cell `c` in ghost 30. -/
def PageIdx (pidx : Sym) : Prop :=
  ∀ (env : Env) (c : Nat), c < 2 ^ 32 → env.vars 30 = BitVec.ofNat 64 c →
    pidx.eval env = BitVec.ofNat 64 (c / pageCells)

/-- **`coff` is the cell's offset** `32 (c mod 2^16)` in its page. -/
def CellOff (coff : Sym) : Prop :=
  ∀ (env : Env) (c : Nat), env.vars 30 = BitVec.ofNat 64 c →
    coff.eval env = BitVec.ofNat 64 (cellBytes * (c % pageCells))

/-! ## The model's stages -/

namespace Bump

variable (s : SegMem GPow) (c : Nat)

/-- `ensure(c)`. -/
def s1 : SegMem GPow := s.ensure c

/-- `over(c)`'s cell and machine. -/
def x0 : Cell := ((s.ensure c).over c).1
def sO : SegMem GPow := ((s.ensure c).over c).2

/-- The overlay cell's count raised. -/
def sC : SegMem GPow := (sO s c).setSlot c { x0 s c with count := (x0 s c).count + 1 }

/-- `bump(c)`. -/
def sB : SegMem GPow := (s.bump c).2

end Bump

open Bump

namespace RC

variable (r : RC) (c : Nat)

/-- **The machine on its segment as `sc`**, the tables' facts `E`. -/
def SegQ (sc : SegMem GPow) (E : RtState → SegHdrs → Option GPowHdr → Prop)
    (d : MachineData) : Prop :=
  ∃ σc hc tbc, r.Seg σc hc sc tbc d ∧ E σc hc tbc

/-- **`bump(c)`'s own precondition**: the piece's own (`Loc`), the cell below `MAX_CELLS`, the
cell's count's room, `nbump`'s room. -/
structure BLoc : Prop where
  pre : r.Loc
  lt : c < maxCells
  fit : (r.s.slot c).1.count + 1 < 2 ^ 32
  nbump : r.s.seg.nbump + 1 < 2 ^ 8

/-- **`bump(c)`'s precondition**: the piece's (`Pre`), the cell below `MAX_CELLS`, its count's
room, `nbump`'s room. -/
structure BPre : Prop where
  pre : r.Pre
  lt : c < maxCells
  fit : CountsFit 1 r.s
  nbump : r.s.seg.nbump + 1 < 2 ^ 8

variable {r c} in
/-- A bump's precondition holds its own. -/
theorem BPre.toBLoc (B : r.BPre c) : r.BLoc c :=
  ⟨B.pre.toLoc, B.lt, B.fit c, B.nbump⟩

instance {r : RC} {c : Nat} : CoeOut (r.BPre c) (r.BLoc c) := ⟨BPre.toBLoc⟩

/-! ## The cuts' facts; ghost 30 the cell at each -/

def qE (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ r.SegQ r.s anyE d

/-- The own cell's page in range, its page's pointer's slot (ghost 21). -/
def qPage (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ r.s.own c = true ∧ c / pageCells < r.c.n ∧
    r.SegQ (s1 r.s c) anyE d ∧ g 21 = r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells))

/-- The own cell (ghost 22) and its page (31). -/
def qCell (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ r.s.own c = true ∧ c / pageCells < r.c.n ∧
    r.SegQ (s1 r.s c) anyE d ∧ g 31 = r.c.pg (c / pageCells) ∧ g 22 = cellAddr r.c.pg c

/-- `over`'s cell (ghost 23) in its bucket. -/
def qOver (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ r.s.own c = false ∧
    r.SegQ (sO r.s c) (fun _ hc _ ↦ OverAt hc c (g 23)) d ∧ CellAt d.dmem (g 23) (x0 r.s c)

/-- The cell and its count before the bump (ghost 90). -/
def CntG (g : Nat → BitVec 64) : Prop := g 90 = BitVec.ofNat 64 (r.s.slot c).1.count

/-- The pending count's room: the length (ghost 36), `nbump` (37), the cell's count (90). -/
def qPend (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ (r.s.own c = false ∧ r.CntG c g) ∧
    r.SegQ (sC r.s c) (fun _ hc _ ↦ (sC r.s c).seg.pending.size < hc.x.pending.cap.toNat) d ∧
    g 36 = BitVec.ofNat 64 (sC r.s c).seg.pending.size ∧ g 37 = BitVec.ofNat 64 (sC r.s c).seg.nbump

/-- The pending counts' pointer (ghost 39). -/
def qPendS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 c ∧ (r.s.own c = false ∧ r.CntG c g) ∧
    r.SegQ (sC r.s c) (fun _ hc _ ↦ (sC r.s c).seg.pending.size < hc.x.pending.cap.toNat ∧
      g 39 = hc.x.pending.ptr) d ∧
    g 36 = BitVec.ofNat 64 (sC r.s c).seg.pending.size ∧ g 37 = BitVec.ofNat 64 (sC r.s c).seg.nbump

/-- `bump(c)` done: the pending counts' length (ghost 40), the cell's count before it (90). -/
def qTag (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 40 = BitVec.ofNat 64 (sB r.s c).seg.pending.size ∧ r.CntG c g) ∧ r.SegQ (sB r.s c) anyE d

end RC

end

/-! ## The stages' facts -/

public section

open Bump

/-! ## The leaves' write ranges, the count spilled to the frame's `o` -/

theorem limOk_cellAt {o : Nat} (ho : o + 8 ≤ 1160) : limOk (limCellAt o) = true := by
  simp [limOk, limCellAt, ho]

/-- Frame ranges below the rows' area. -/
def FrameLim (fl : List (Nat × Nat × Nat)) : Prop := ∀ q ∈ fl, q.1 = 0 ∧ q.2.2 ≤ 1160

theorem FrameLim.nil : FrameLim [] := fun _ h ↦ by cases h

/-- One frame range below the rows' area. -/
theorem FrameLim.one {o e : Nat} (he : e ≤ 1160) : FrameLim [(0, o, e)] := fun q hq ↦ by
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, he⟩

theorem limOk_overAt {o : Nat} {fl : List (Nat × Nat × Nat)} (ho : o + 8 ≤ 1160)
    (hfl : FrameLim fl) : limOk (limOverAt o fl) = true := by
  refine List.all_eq_true.2 fun q hq ↦ ?_
  simp only [limOverAt, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | hq | rfl
  · simp [ho]
  · obtain ⟨h0, h1⟩ := hfl q hq
    simp [h0, h1]
  · decide

theorem limOk_overAt0 {o : Nat} {fl : List (Nat × Nat × Nat)} (ho : o + 8 ≤ 1160)
    (hfl : FrameLim fl) : limOk ((0, 0, 8) :: limOverAt o fl) = true := by
  have := limOk_overAt ho hfl
  simp only [limOk, List.all_cons] at this ⊢
  simpa using this

/-- The overlay cell's leaf writes the frame or the cell's count. -/
theorem limOverAt_cls {o : Nat} {fl : List (Nat × Nat × Nat)} (ho : o + 8 ≤ 1160)
    (hfl : FrameLim fl) :
    ∀ q ∈ limOverAt o fl, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ q = (3, 24, 28) := by
  intro q hq
  simp only [limOverAt, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | hq | rfl
  · exact .inl ⟨rfl, by dsimp only; omega⟩
  · obtain ⟨h0, h1⟩ := hfl q hq
    exact .inl ⟨h0, by omega⟩
  · exact .inr rfl

/-- With a call's return slot. -/
theorem limOverAt_cls0 {o : Nat} {fl : List (Nat × Nat × Nat)} (ho : o + 8 ≤ 1160)
    (hfl : FrameLim fl) :
    ∀ q ∈ (0, 0, 8) :: limOverAt o fl, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ q = (3, 24, 28) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact .inl ⟨rfl, by decide⟩
  · exact limOverAt_cls ho hfl q hq

/-- The overlay cell's leaf's ranges from region `3` on: the cell's count. -/
theorem limOverAt_high {o : Nat} {fl : List (Nat × Nat × Nat)} (hfl : FrameLim fl)
    {q : Nat × Nat × Nat} (hq : q ∈ limOverAt o fl) (h3 : 3 ≤ q.1) : q = (3, 24, 28) := by
  simp only [limOverAt, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | hq | rfl
  · simp at h3
  · rw [(hfl q hq).1] at h3; omega
  · rfl

variable {T : Type}

theorem s1_own (s : SegMem GPow) (c : Nat) : (s1 s c).own c = s.own c := rfl

theorem sC_pending (s : SegMem GPow) (c : Nat) :
    (sC s c).seg.pending = s.seg.pending ∧ (sC s c).seg.nbump = s.seg.nbump ∧
      (sC s c).seg.own = s.seg.own ∧ (sC s c).mem.g = s.mem.g := by
  obtain ⟨h1, h2, h3⟩ := RowKit.over_seg_pending (s.ensure c) c
  have ho := RowKit.over_segOwn (s.ensure c) c
  unfold sC SegMem.setSlot
  split
  · exact ⟨h1, h2, ho, by simp only [ProverAsm.Model.Execute.Mem.setCell]; rw [sO, h3]; rfl⟩
  · exact ⟨h1, h2, ho, by rw [sO, h3]; rfl⟩

theorem sC_own_g (s : SegMem GPow) (c : Nat) :
    (sC s c).seg.own = (sO s c).seg.own ∧ (sC s c).mem.g = (sO s c).mem.g := by
  obtain ⟨-, -, ho, hg⟩ := sC_pending s c
  have h1 := RowKit.over_segOwn (s.ensure c) c
  have h2 := (RowKit.over_seg_pending (s.ensure c) c).2.2
  exact ⟨ho.trans (by rw [sO, h1]; rfl), hg.trans (by rw [sO, h2]; rfl)⟩

/-- **`bump(c)` on another cell**: the overlay cell's count raised (`sC`), the pending count
pushed, `nbump` raised. -/
theorem sB_other (s : SegMem GPow) {c : Nat} (hown : s.own c = false) :
    sB s c = { sC s c with
      seg.pending := (sC s c).seg.pending.push ((sC s c).seg.nbump, c)
      seg.nbump := (sC s c).seg.nbump + 1 } := by
  rw [sB, SegMem.bump_other _ _ hown]
  rfl

/-- **`bump(c)` on an own cell**: its count, `counts` and `nbump` raised. -/
theorem sB_own (s : SegMem GPow) {c : Nat} (hown : s.own c = true) :
    sB s c = { s1 s c with
      mem := (s1 s c).mem.setCell c
        { (s1 s c).mem.cells c with count := ((s1 s c).mem.cells c).count + 1 }
      seg.counts := max (s1 s c).seg.counts (((s1 s c).mem.cells c).count + 1)
      seg.nbump := (s1 s c).seg.nbump + 1 } := by
  rw [sB, SegMem.bump_own_eq _ _ hown]; rfl

theorem sB_pending_own (s : SegMem GPow) {c : Nat} (hown : s.own c = true) :
    (sB s c).seg.pending = s.seg.pending := by
  rw [sB_own s hown]; rfl

theorem sB_pending_other (s : SegMem GPow) {c : Nat} (hown : s.own c = false) :
    (sB s c).seg.pending.size = s.seg.pending.size + 1 := by
  rw [sB_other s hown, Array.size_push, (sC_pending s c).1]

/-- **`bump(c)` keeps the rows' counts.** -/
theorem sB_rows (s : SegMem GPow) (c : Nat) : (sB s c).seg.rows = s.seg.rows := by
  cases h : s.own c
  · rw [sB_other s h]
    show (sC s c).seg.rows = _
    have e1 : (sC s c).seg.rows = (sO s c).seg.rows := by unfold sC SegMem.setSlot; split <;> rfl
    rw [e1]
    unfold sO SegMem.over
    cases (s.ensure c).foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl
  · rw [sB_own s h]; rfl

/-- **`bump(c)` keeps the rows' counts**, on the model's machine. -/
theorem bump_rows (s : SegMem GPow) (c : Nat) : (s.bump c).2.seg.rows = s.seg.rows := sB_rows s c

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
