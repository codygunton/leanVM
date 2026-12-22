module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowEval
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run
public import ProverX64V3Clmul.Hints.Find.Ends

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the g-power table's words, from `Held`

The `Mem`'s `GPow` at `ma + 48` (`MemFullAt.gpow`) as the modes' walks load it from region `2`:
the strides' pointer (`56`) and count (`64`), the index's slots' pointer (`80`), slot count (`88`)
and tags' pointer (`104`), the first powers (`184 + 8 i`); and the index as `FindProof.Co` reads it
(`idxOf`), with its blocks among the loop's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr GPowAt IndexAt)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

@[expose] public section

/-- The `Mem`'s index as the probe reads it: `2 ^ e` slots at `slots`, their tags at `tags`. -/
def idxOf (h : GPowHdr) (t : GPow) : ProverX64V3Clmul.Hints.FindProof.Co :=
  ⟨t.index, Nat.log2 t.index.slots.size, h.index.slots, h.index.tags⟩

end

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
theorem ma_add (a b : Nat) : c.ma + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.ma + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The `GPow` in memory. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.gp {d : DataMem} (H : Held c s d) : GPowAt d (c.ma + BitVec.ofNat 64 48) s.hm.gh s.mem.g :=
  H.mem.gpow

/-- The index in memory. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.idx {d : DataMem} (H : Held c s d) :
    IndexAt d (c.ma + BitVec.ofNat 64 72) s.hm.gh.index s.mem.g.index := by
  have := H.gp.2.2.2.1
  rwa [ma_add] at this

section
variable {ex : List Region} {ro : List Nat} {ret : BitVec 64}

/-- The strides' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l56 (h : On c s L m) : (c.env m ex ro ret).load 2 56 8 = s.hm.gh.strides := by
  have hw := h.held.gp.1.2.1
  rw [E3.mem_load (by rw [ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The index's slot count. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l88 (h : On c s L m) :
    (c.env m ex ro ret).load 2 88 8 = BitVec.ofNat 64 s.mem.g.index.slots.size := by
  have hw := h.held.idx.1.2.2.1
  exact E3.mem_load (by rw [ma_add] at hw; exact hw)

/-- The index's slots' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l80 (h : On c s L m) : (c.env m ex ro ret).load 2 80 8 = s.hm.gh.index.slots := by
  have hw := h.held.idx.1.2.1
  rw [E3.mem_load (by rw [ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The index's tags' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l104 (h : On c s L m) : (c.env m ex ro ret).load 2 104 8 = s.hm.gh.index.tags := by
  have hw := h.held.idx.2.1.2.1
  rw [E3.mem_load (by rw [ma_add, ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The first power `first[i]`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lFirst (h : On c s L m) {i : Nat} (hi : i < 64) :
    (c.env m ex ro ret).load 2 (184 + 8 * i) 8 = (s.mem.g.first[i]!).lane.toBitVec := by
  have gp := h.held.gp
  have hfi : i < s.mem.g.first.size := by rw [gp.2.2.2.2.2.1]; exact hi
  have hw := gp.2.2.2.2.2.2 i hfi
  rw [ma_add, show 48 + (ProverX64V3Clmul.Hints.firstOff + 8 * i) = 184 + 8 * i by
    simp only [ProverX64V3Clmul.Hints.firstOff]; omega] at hw
  rw [E3.mem_load hw, getElem!_pos s.mem.g.first i hfi, lane_ofNat]

end

/-- **The index as the probe reads it**, from `Held`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.co {d : DataMem} (H : Held c s d) : (idxOf s.hm.gh s.mem.g).At d := by
  have hb : ∀ r ∈ s.hm.gh.blocks s.mem.g, r ∈ s.blocks := fun r hr ↦
    LS.mem_blocks.1 (by simp only [MemHdrs.blocks, List.mem_append]; exact .inr hr)
  have hsl := (H.live _ (hb (s.hm.gh.index.slots, 16 * s.mem.g.index.slots.size)
    (by simp [GPowHdr.blocks, IndexHdr.blocks]))).2.2
  have htg := (H.live _ (hb (s.hm.gh.index.tags, s.mem.g.index.slots.size)
    (by simp [GPowHdr.blocks, IndexHdr.blocks]))).2.2
  exact ProverX64V3Clmul.Hints.FindProof.Co.At.of_indexAt H.idx H.mem.inv.index_wf hsl htg

omit [Host] in
/-- A block of the `GPow` is one of the loop's. -/
theorem gblock {r : Region} (hr : r ∈ s.hm.gh.blocks s.mem.g) : r ∈ s.blocks :=
  LS.mem_blocks.1 (by simp only [MemHdrs.blocks, List.mem_append]; exact .inr hr)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
