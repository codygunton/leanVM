module

public import ProverAsm.Witness.X64.BlockLanes.Facts
public import ProverAsm.Witness.X64.BlockLanes.Model
public import ProverAsm.Witness.X64.BlockLanes.LanesCall
public import ProverAsm.Witness.X64.Tramp.Round.Words

/-!
# `block_lanes_into`'s return, from what its body leaves

The body ends with the buffer (`malloc`'s block of `8 · len` bytes) the function's only live block,
every segment `mm < 24 / depth` committed into it (`SegDone`: lane `l`'s word `w`'s run of 64
words the transpose of the state after `depth · mm` rounds, `commitRows`), and the `Vec` (capacity,
pointer, length) at the result. `post_of` turns that into `BlockLanesIntoPost`:

- `col_of_segDone`: the committed segments are the model's padding block's lanes, word by word
  (`blockLanesInto_col_eq`);
- `post_of`: the runtime's frame (`RtPost`), nothing given to the runtime (`NoGift`: it owns only
  what it owned or what was unmapped), the hole left alone (`HoleKept`, carried by `RtNow` from
  the entry), the buffer fresh (`Fresh`) and the only new live block
  (`RtNow`'s live list: the two `calloc`'d buffers are freed before the return).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Witness (commitRows blockLanesInto image)
open ProverAsm.Contract.Layout (blockLanesWords)
open ProverAsm.Contract.KeccakGkr (BlockLanesPost slotRegions)
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Statement.Commit.X64 (Fresh)

@[expose] public section

/-- **The committed segments**: for each segment `mm < M`, lane `l`, word `w` and instance `z`, the
buffer's word `(25·mm + l)·512 + 64·w + z` is the model's commit. -/
def SegDone (x : Ctx) (buf : BitVec 64) (M : Nat) (d : DataMem) : Prop :=
  ∀ mm < M, ∀ l < 25, ∀ w < 8, ∀ z < 64,
    WordAt d (blDst buf mm l w z) 8 (commitRows x.depth #[] mm l w z).toNat

/-- **The slot's rounds** below `R`: with a slot at `b`, word `j` of round `r` is the model's image. -/
def SlotDone (x : Ctx) (R : Nat) (d : DataMem) : Prop :=
  ∀ b, x.sl = some b → ∀ r < R, ∀ j < 12800,
    WordAt d (b + BitVec.ofNat 64 (8 * (r * 12800 + j))) 8 (image #[] r j).toNat

/-- **The slot's rounds survive** a write that misses the slot. -/
theorem SlotDone.keep {x : Ctx} {R : Nat} {d d' : DataMem} (h : SlotDone x R d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ p, x.InSlot p → ¬ W p) (hR : R ≤ 25) :
    SlotDone x R d' := fun b hb r hr j hj ↦
  (h b hb r hr j hj).of_sameOutside hs fun i hi _ ↦ hW _ ⟨b, hb, by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega⟩

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
theorem blockLanesWords_eq : blockLanesWords x.depth = x.len := by
  unfold blockLanesWords Ctx.len Ctx.q
  omega

/-- **The buffer holds the padding block's lanes** once every segment is committed. -/
theorem col_of_segDone (hx : Ok x) {buf : BitVec 64} {d : DataMem} (h : SegDone x buf x.q d) :
    ∀ i < blockLanesWords x.depth, WordAt d (off buf (8 * i)) 8
      ((blockLanesInto x.depth #[] (x.sl.map fun _ ↦ ⟨0, 12800⟩) ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col i).toNat := by
  intro i hi
  have hi' : i < 25 * (24 / x.depth) * 512 := hi
  have hq : 24 / x.depth = x.q := rfl
  rw [hq] at hi'
  have hmm : i / 512 / 25 < x.q := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by omega))
  have hw := h (i / 512 / 25) hmm (i / 512 % 25) (Nat.mod_lt _ (by decide)) (i % 512 / 64)
    (by omega) (i % 64) (Nat.mod_lt _ (by decide))
  rw [ProverAsm.Witness.X64.BlockLanes.blockLanesInto_col_eq (fun sl h ↦ by
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl) hx.depthPos hx.depthDvd hi]
  have e : blDst buf (i / 512 / 25) (i / 512 % 25) (i % 512 / 64) (i % 64) = off buf (8 * i) := by
    unfold blDst off
    congr 2
    omega
  rwa [e] at hw

omit [Kraken.Labels] in
/-- A word's bytes, as a `usize`. -/
theorem usizeAt_of_wordAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : WordAt d a 8 n) :
    UsizeAt d a n := by
  have hlt : n < 2 ^ 64 := by
    have := h.2
    have hb := ProverAsm.Runtime.LibcWitness.wordOf_lt d a
    omega
  refine ⟨hlt, fun i hi ↦ ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have e := (List.getElem?_eq_getElem hi).symm.trans
    (ProverAsm.Witness.X64.Tramp.Round.wordBytes_getElem? n.toUInt64 hi8)
  rw [ProverAsm.Runtime.WordAt.byte h hi8, e,
    ProverAsm.Witness.X64.Tramp.Run.byteOf_eq]
  congr 2
  exact (congrArg (· / 256 ^ i) (Nat.mod_eq_of_lt hlt)).symm

/-- **The return**: from the runtime now with the buffer the function's only block, the callee-saved
registers and the mapped memory kept, memory changed only on the stack, in the runtime's memory,
where there was no data memory, in the result and in the slot, the `Vec` at the result, every segment
committed and the slot's rounds stored, `BlockLanesPost`. -/
theorem post_of (hx : Ok x) {m' : MachineData} {buf : BitVec 64}
    (hrt : RtNow x [(buf, 8 * x.len)] m'.dmem) (hal : buf.toNat % 8 = 0) (hbuf0 : buf ≠ 0)
    (hsv : SavedRel (rtRel x.σ0.own) x.m0 m') (hdf : m'.df = false)
    (hframe : SameOutside x.m0.dmem m'.dmem
      (fun p ↦ scratch x.m0 x.S p ∨ x.σ0.own p ∨ Unm x.m0 p ∨ InRange x.res 24 p ∨ x.InSlot p))
    (hcap : WordAt m'.dmem x.res 8 x.len) (hptr : WordAt m'.dmem (off x.res 8) 8 buf.toNat)
    (hlen : WordAt m'.dmem (off x.res 16) 8 x.len) (hseg : SegDone x buf x.q m'.dmem)
    (hsd : SlotDone x 25 m'.dmem) : BlockLanesPost x.rt x.S x.σ0 x.depth x.sl x.m0 m' := by
  obtain ⟨σ', ⟨hinv, hla, hgot⟩, -, hlive, hown, hborn, hhole, hthr⟩ := hrt
  have hq := hx.q_pos
  have hn : 0 < 8 * x.len := by unfold Ctx.len; omega
  have hmem : (buf, 8 * x.len) ∈ σ'.live := by rw [hlive]; exact List.mem_cons_self
  obtain ⟨hbM, hbW, -, -⟩ := hla.2.2 _ hmem
  have hlenW : blockLanesWords x.depth = x.len := blockLanesWords_eq
  have hlen63 : x.len < 2 ^ 63 := by
    have := q_le x; unfold Ctx.len; omega
  refine ⟨σ', buf, x.len, ⟨rtPost_saved hsv fun _ h ↦ h, hinv, hla, fun p hp ↦ hframe p fun h ↦ hp ?_,
      fun p hp ↦ ?_, hgot, hthr⟩, fun p hp ↦ hown p hp, hhole, hlive, hdf,
    ⟨x.len, usizeAt_of_wordAt hcap, usizeAt_of_wordAt hptr, by
      rw [hlenW]; exact usizeAt_of_wordAt hlen, hlenW.le, hlen63, hbuf0, hal⟩,
    usizeAt_of_wordAt hcap, ⟨⟨hbM, hbW, fun i hi ↦ ?_⟩, hmem, fun h0 ↦ ?_⟩, ?_, ?_⟩
  · rcases h with h | h | h | h | ⟨b, hb, h⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr ⟨(b, 2560000), by simp [slotRegions, hb], h⟩)))
  · rcases hown p hp with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · have hb := hborn _ List.mem_cons_self i hi
    refine ⟨hb.elim .inl fun h ↦ .inr (.inl h), hla.1 _ hmem i hi, fun hs ↦ ?_⟩
    rcases hb with h | h
    · exact (hx.stackOff hs).1 h
    · exact (hx.stackOff hs).2.1 h
  · -- the buffer was not live at the entry: the live blocks are apart
    have hp := hla.2.1
    unfold LiveDisjoint at hp
    rw [hlive] at hp
    have := (List.pairwise_cons.mp hp).1 _ h0
    unfold Apart at this
    omega
  · intro i hi
    rw [hlenW] at hi
    exact col_of_segDone hx hseg i (by rw [hlenW]; exact hi)
  · intro b hb i hi
    have h := hsd b hb (i / 12800) (by omega) (i % 12800) (Nat.mod_lt _ (by decide))
    rw [hb, Option.map_some, show i = i / 12800 * 12800 + i % 12800 by omega,
      ProverAsm.Witness.X64.BlockLanes.blockLanesInto_ext_eq (by omega) (Nat.mod_lt _ (by decide))]
    exact h

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
