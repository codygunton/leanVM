module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Vals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s observes under a run: the cuts' regions

`PC.Run`: the run `ρ` that holds the handler's bytes, at the piece's model. Each cut of the observes and of `get` is within the bytes of `ρ`: the frame and the
segment (`cut0`); the page table's slot, which the code only reads (`cut_slot`); an own cell (`cut_own`), the slot's cell (`CellIn`, `cut_cell`); the event's
slot (`QS`, `cut_ev`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The run of the piece**: it holds the handler's bytes; the piece's model has the ranges of the handler's, and room for two looks. -/
structure PC.Run [Host] (ρ : RunCfg) (r : PC) : Prop where
  ok : ρ.Ok
  full : ρ.Full
  hin : HIn ρ r.c.toHCtx
  ranges : SegMem.SameRanges r.c.s r.s
  room : Room ρ r.s 2 1

/-- **Where the slot's cell of `x` lies**: an own cell in its page, any other in a block of the tables. -/
def CellIn [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (x : Nat) (d : MachineData) (a : BitVec 64) : Prop :=
  (s0.own x = true ∧ x / 65536 < r.c.n ∧ a = cellAddr r.c.pg x) ∨ InBlock r.c (s0.slot x).2 d a

/-- **At the event's slot's cut**: `Gh`, `MulMid` at `s0`, the events' capacity and pointer words
at `0(sa)`, `8(sa)`, room for one event, the length in ghost 66, the slot `ptr + 32 len` in ghost
61. -/
def QS [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac s0 d ∧ ∃ cap ptr : Nat, WordAt d.dmem r.c.sa 8 cap ∧
    WordAt d.dmem (r.c.sa + 8#64) 8 ptr ∧ s0.seg.events.size < cap ∧
    g 66 = BitVec.ofNat 64 s0.seg.events.size ∧
    g 61 = BitVec.ofNat 64 ptr + BitVec.ofNat 64 (32 * s0.seg.events.size)

end

public section

variable [Host] {ρ : RunCfg} {r : PC} {B : Cut2} {g : Nat → BitVec 64} {s0 : SegMem GPow} {x : Nat}

omit [Host] in
theorem CellIn.of_same [Kraken.Labels] {d d' : MachineData} {a : BitVec 64} (h : CellIn r s0 x d a) (he : ∀ p, d'.dmem.get? p = d.dmem.get? p) :
    CellIn r s0 x d' a := h.imp_right fun h ↦ h.of_same he

omit [Host] in
/-- The events' block, room for one event: one of the segment's blocks. -/
theorem events_mem {s : SegMem GPow} {h : SegHdrs} (hlt : s.seg.events.size < h.x.events.cap.toNat) :
    (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ h.blocks := by
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  rw [blocks_eq]
  refine List.mem_append_left _ ?_
  simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]

namespace PC.Run

/-- **A cut of the piece is within the run's bytes**: region `2 + j` is `more[j]`, which the run may read, and write unless the cut reads it only. -/
theorem cut (W : r.Run ρ) (hg : r.Gh g) {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more) {d : DataMem}
    (hm : ∀ j q, more[j]? = some q → ∀ i < q.2, ρ.Rd d (g q.1 + BitVec.ofNat 64 i) ∧ (2 + j ∉ B.ro → ρ.Wr d (g q.1 + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro j b n hb i hi
  have hb' : (B.envAt 0 g r.m).regions[j]? = some (b, n) := hb
  rw [regions_gh hrs hg] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := W.ok.stk d _ (W.hin.frame _ (ProverAsm.Runtime.inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := W.hin.seg d _ (ProverAsm.Runtime.inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | j + 2 =>
    obtain ⟨q, hq, he⟩ : ∃ q, more[j]? = some q ∧ (g q.1, q.2) = (b, n) := by simpa using hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Nat.add_comm j 2]
    exact hm j q hq i hi

/-- The frame and the segment. -/
theorem cut0 (W : r.Run ρ) (hg : r.Gh g) (hrs : B.rs = rsFS ++ []) {d : DataMem} : B.In (ρ.Rd d) (ρ.Wr d) g := W.cut hg hrs fun _ _ h ↦ by simp at h

/-- One more region, which the run may write. -/
theorem cut_one (W : r.Run ρ) (hg : r.Gh g) {j n N : Nat} (hrs : B.rs = rsFS ++ [(j, n)]) {d : DataMem} (hm : Has ρ d (g j) N) (hn : n ≤ N) :
    B.In (ρ.Rd d) (ρ.Wr d) g := W.cut hg hrs fun i q hq ↦ by
  match i with
  | 0 =>
    obtain rfl : (j, n) = q := by simpa using hq
    exact fun i hi ↦ (hm i (Nat.lt_of_lt_of_le hi hn)).imp_right fun h _ ↦ h
  | i + 1 => simp at hq

/-- The page table's slot of the cell `x`. -/
theorem cut_slot (W : r.Run ρ) (hg : r.Gh g) (hrs : B.rs = rsFS ++ slotR) (hn : x / 65536 < r.c.n)
    (h60 : g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (x / 65536))) (hro : 2 ∈ B.ro := by decide) {d : DataMem} : B.In (ρ.Rd d) (ρ.Wr d) g :=
  W.cut hg hrs fun j q hq i hi ↦ by
  match j with
  | 0 =>
    obtain rfl : (60, 8) = q := by simpa [slotR] using hq
    refine ⟨?_, fun h ↦ absurd hro h⟩
    dsimp only at hi ⊢
    rw [h60, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact W.hin.pgt _ _ (ProverAsm.Runtime.inRange_at _ (by show _ < 8 * r.c.n; omega))
  | j + 1 => simp [slotR] at hq

/-- An own cell. -/
theorem cut_own (W : r.Run ρ) (hs : SegMem.SameRanges r.c.s s0) (hg : r.Gh g) (hrs : B.rs = rsFS ++ cellR) (ho : s0.own x = true) (hn : x / 65536 < r.c.n)
    (h63 : g 63 = cellAddr r.c.pg x) {d : DataMem} : B.In (ρ.Rd d) (ρ.Wr d) g := by
  have ho' : r.c.s.own x = true := by
    unfold SegMem.own at ho ⊢
    rwa [← hs.1]
  exact W.cut_one hg hrs (N := 32) (h63 ▸ W.hin.has_cell (by show x < pageCells * r.c.n; unfold pageCells; omega) ho' d) (by decide)

/-- The slot's cell. -/
theorem cut_cell (W : r.Run ρ) (hs : SegMem.SameRanges r.c.s s0) (hg : r.Gh g) (hrs : B.rs = rsFS ++ cellR) {d : MachineData} (hc : CellIn r s0 x d (g 63)) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  rcases hc with ⟨ho, hn, h63⟩ | ⟨σ, h, tb, hinv, hla, H, hgm, b, hb, o, ho, he⟩
  · exact W.cut_own hs hg hrs ho hn h63
  · exact W.cut_one hg hrs (N := 32) (he ▸ (W.hin.has_block W.ok hinv hla H hgm hb).sub ho) (by decide)

/-- The event's slot. -/
theorem cut_ev (W : r.Run ρ) {d : MachineData} (hQ : QS r s0 g d) (hrs : B.rs = rsFS ++ [(61, 8)]) : B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, M, cap, ptr, hcap, hptr, hlt, -, h61⟩ := hQ
  obtain ⟨σ1, h1, tb1, hs, -, hOn, -⟩ := M.step
  have hv := hOn.held.full.seg.events
  have ecap : h1.x.events.cap.toNat = cap := hv.1.2.symm.trans hcap.2
  have e1 : h1.x.events.ptr.toNat = ptr := hv.2.1.2.symm.trans hptr.2
  have eptr : BitVec.ofNat 64 ptr = h1.x.events.ptr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← e1, Nat.mod_eq_of_lt h1.x.events.ptr.isLt]
  have hlt' : s0.seg.events.size < h1.x.events.cap.toNat := ecap ▸ hlt
  refine W.cut_one hg hrs (N := 8) ?_ (Nat.le_refl _)
  rw [h61, eptr]
  exact (W.hin.has_block W.ok hs.frame.2.1 hs.frame.2.2.1 hOn.held hs.g (events_mem hlt')).sub (by dsimp only; omega)

end PC.Run

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
