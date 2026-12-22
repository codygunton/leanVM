module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the cuts' frame

The piece runs its cuts (`Back.Put.Cuts`) as `At2` over its own entry `m`, with the frame and the
model of `Arith/Put/` (`PCtx`, `PPre`, `gE`, `Gh`, `Stepped`, the model along the cuts `s0` to
`s3`): the cell `t` in RBX, the value in the frame. Its own:

- `bFr`: the frame's bytes the piece writes, `144(%rsp)` (the not-own flag, then the events'
  length) and `208(%rsp)` (lane 2);
- `BF`, the facts at every cut, and each cut's own (`BE` … `BX`);
- `H22`, `H23`: the cell's bytes and the new event's, which `At2`'s frame admits once the cut
  that held them is left;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx gE Gh Stepped s0 cx s1 s2 s3 Flag
  SlotPlace gE_base gE_fixed hframe regions_rs base_rs wf_rs stepped_refl)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The frame's bytes the piece writes** (from `R`): the not-own flag and then the events'
length at `144(%rsp)`, lane 2 at `208(%rsp)`. -/
def bFr : List (Nat × Nat) := [(144, 8), (208, 8)]

/-- **The facts at every cut**: the ghosts, the direction flag clear, the machine stepped to `s'`
with `Q`. -/
def BF [Kraken.Labels] (X : PCtx) (s' : SegMem GPow) (Q : SegHdrs → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Gh X g ∧ d.df = false ∧ Stepped X bFr s' Q d

/-- The cell's 32 bytes (ghost 22), from the cut `cell` on. -/
def H22 : (Nat → BitVec 64) → BitVec 64 → Prop := fun g a ↦ InRange (g 22) 32 a

/-- The cell's bytes and the new event's (ghost 23), from the cut `evSlot` on. -/
def H23 : (Nat → BitVec 64) → BitVec 64 → Prop := fun g a ↦
  InRange (g 22) 32 a ∨ InRange (g 23) 32 a

/-- At `entry` (8805): the entry's machine. -/
def BE [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  BF X X.s fun _ ↦ True

/-- At `ens` (8813): `ensure` done; `t`'s low half (ghost 49). -/
def BN [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s0 X) (fun _ ↦ g 49 = BitVec.ofNat 64 X.t) g

/-- At `pgSlot` (8839): an own cell, its page one of the `n`; the cell's offset in its page
(ghost 36), the page's index (ghost 37); the not-own flag. -/
def BP [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s0 X) (fun _ ↦ X.s.own X.t = true ∧ X.t / pageCells < X.c.n ∧
    g 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
    g 37 = BitVec.ofNat 64 (X.t / pageCells) ∧ Flag X g) g

/-- At `cell` (8844): the slot's cell at ghost 22, where it lies; the not-own flag. -/
def BC [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BF X (s1 X) (fun h2 ↦ CellAt d.dmem (g 22) (cx X) ∧ SlotPlace X h2 (g 22) ∧ Flag X g) g d

/-- At `stored` (8867): the cell was not written; its old state (ghost 48); the flag. -/
def BT [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ Flag X g) g

/-- At `grow` (8876): not own; the old state; the events' length (ghost 38) below the capacity. -/
def BG [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s2 X) (fun h2 ↦ X.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat) g

/-- At `evSlot` (8882): as at `grow`, the events' pointer (ghost 39). -/
def BV [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s2 X) (fun h2 ↦ X.s.own X.t = false ∧ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
    g 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
    (s2 X).seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr) g

/-- At `linked` (8889): the event pushed if not own; the old state. -/
def BL [Kraken.Labels] (X : PCtx) (g : Nat → BitVec 64) : MachineData → Prop :=
  BF X (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state)) g

/-- At `afterSpread` (9571) and `exit` (8895): `put` done. -/
def BX [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  BF X (X.s.put X.t X.v) fun _ ↦ True

/-- **At cut `B` under `P`**, the frame admitting `H`, for some ghosts. -/
def AtB [Host] (k : Nat) (X : PCtx) (B : Cut2) (H : (Nat → BitVec 64) → BitVec 64 → Prop)
    (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k X.m 8 (Out (pctx X)) H B P g st

end

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **The alignment fact**: the frame's `72` (`64(%rsp)`) is 16-aligned. -/
theorem bounds_ok (hal : X.c.R.toNat % 16 = 0) {env : Env} (hb : env.base 0 = X.c.R - 8#64) :
    ∀ q ∈ frameAligned, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [frameAligned, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show X.c.R - 8#64 + BitVec.ofInt 64 ((72 : Nat) : Int) = X.c.R + BitVec.ofNat 64 64 by
      rw [show BitVec.ofInt 64 ((72 : Nat) : Int) = 8#64 + BitVec.ofNat 64 64 from rfl]; ring,
    BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
  have : X.c.R.toNat % 2 ^ 4 = 0 := hal
  rw [this]
  decide

/-- The entry's register `r`, below ghost 18: the machine's. -/
theorem gE_reg (r : Reg64) : X.m.regs.get64 r = gE X r.idx :=
  ((gE_fixed (X := X)).regs r).symm

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : PPre X) {aa ab : Nat}
    (hB : BPutPre X.c aa ab X.ac X.s X.t X.v X.m) :
    Match (entry.envAt k (gE X) X.m) entry.S X.m := by
  have hg := gE_base H
  have M := H.mid
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := entry) (rest := []) rfl (g := gE X) (d := X.m)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have ht64 : X.t < 2 ^ 64 := by
    have := hB.tLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [entry, mkCut, baseRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf X.m = (entry.envAt k _ X.m).base 0 + BitVec.ofInt 64 8
      rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.m.regs.get64 .rbx = gE X 33
      rw [hg.t]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
      exact hB.rbx
    · exact gE_reg .r12
    · exact gE_reg .rbp
    · show X.m.regs.get64 .r14 = gE X 32
      rw [hg.v2]
      exact hB.v2
  · simp only [entry, mkCut, frameWords, segWords, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change X.m.dmem.get? ((entry.envAt k _ X.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ X.m)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
      show ((entry.envAt k _ X.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hB.v64.1)
        (by show (gE X 30).toNat = _; rw [hg.v0]; rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hB.v64.2)
        (by show (gE X 31).toNat = _; rw [hg.v1]; rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hB.v192.1)
        (by show (gE X 30).toNat = _; rw [hg.v0]; rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hB.v192.2)
        (by show (gE X 31).toNat = _; rw [hg.v1]; rfl) i hi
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
  · exact bounds_ok M.align b0 p hp

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (H : PPre X) {aa ab : Nat} (hB : BPutPre X.c aa ab X.ac X.s X.t X.v X.m) :
    At2 k X.m 8 (Out (pctx X)) NoH entry (BE X) (gE X) ⟨X.m, Host.addrOf (k + 8805)⟩ where
  pc := rfl
  fixed := gE_fixed
  wf := wf_rs H rfl (gE_base H) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := entry_match H hB
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) (rest := []) rfl (g := gE X) (d := X.m)
    have hg := gE_base H
    rw [hg.base, hg.sa] at hreg
    have hr' : (entry.envAt k (gE X) X.m).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    match r, hr2 with
    | 0, _ =>
      simp only [List.map_nil, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact out_frame (hframe H)
    | 1, _ =>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact out_seg (hframe H)
  born r hr := by cases hr
  p := ⟨gE_base H, H.mid.df, stepped_refl H⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
