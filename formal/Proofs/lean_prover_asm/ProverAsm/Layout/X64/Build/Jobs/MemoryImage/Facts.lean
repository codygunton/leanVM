module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Frame

/-!
# The memory image's closure: what its cuts carry

The values the cut proof's ghosts stand for, and the memory facts it carries, for a claim `x`
(`Ctx`), block `t`, line `L` of the block (`8` cells) and cell `j` of the line:

- `lineOff t L`, the line's byte offset in a column, and `cellNo t L j`, the cell's index;
- `pageW x t`, the block's page (`0` past the pages), and `cellAddr x i`, cell `i`'s address in its
  page or `Cell::UNWRITTEN`;

`load_wordAt`: a load of `n` bytes that hold `v` is `v`. `Ok.same`: memory at a cut is the entry's
but on the claim's stack, in the columns and where the entry had none.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn cellValues pageLog)

@[expose] public section

/-- Line `L` of block `t`: its byte offset in a column. -/
def lineOff (t L : Nat) : Nat := 8192 * t + 64 * L

/-- Cell `j` of line `L` of block `t`. -/
def cellNo (t L j : Nat) : Nat := 1024 * t + 8 * L + j

namespace Ctx

variable (x : Ctx)

/-- Block `t`'s page in R11: the page, `0` past the pages. -/
def pageW [Kraken.Labels] (t : Nat) : BitVec 64 :=
  if t / 64 < x.mem.pages.size then x.y.pages (t / 64) else 0

/-- Cell `i`'s address: in its page, `Cell::UNWRITTEN` past the pages. -/
def cellAddr [Kraken.Labels] (i : Nat) : BitVec 64 :=
  if i / 2 ^ 16 < x.mem.pages.size then x.y.pages (i / 2 ^ 16) + BitVec.ofNat 64 (32 * (i % 2 ^ 16))
  else addrOf unwrittenCellLabel

/-- Cell `i`. -/
def cellOf (i : Nat) : Cell := cellIn (x.mem.page (i >>> pageLog)) i

/-- Line buffer `k`'s address: frame offset `160 + 64 k`, region offset `168 + 64 k`. -/
def buf (k : Nat) : BitVec 64 := x.fr + BitVec.ofNat 64 (168 + 64 * k)

end Ctx

/-! ## Loads -/

/-- The `n` bytes from `a`, read as `wordOf` reads them, are their little-endian number. -/
theorem wordOf_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : wordOf d a n = ((List.range n).map fun i ↦
        ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum := rfl
    rw [wordOf, List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [natOfBytes_append_single, List.length_map, List.length_range, ← hw, ih, Nat.mul_comm]

/-- **A load of `n` bytes that hold `v`** is `v`. -/
theorem load_wordAt [Kraken.Labels] {env : Env} {r o n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) n v) :
    env.load r o n = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- The bytes of the `ProverAsm.Runtime` and `Sym` readings of a value agree. -/
theorem byteOf_sym (v : BitVec 64) (i : Nat) : Sym.byteOf v i = ProverAsm.Runtime.byteOf v i := by
  rw [Sym.byteOf, ProverAsm.Runtime.byteOf, Nat.pow_mul]

/-- A word's bytes are its `byteOf`s. -/
theorem wordBytes_byteOf (w : UInt64) :
    LeanVM.Protocol.KeccakHash.wordBytes w = (List.range 8).map (Sym.byteOf w.toBitVec) := by
  apply List.ext_getElem (by simp [LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  have hi : i < 8 := by simpa using h2
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range, Sym.byteOf]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 8 * i % 2 ^ 64 % 64 = 8 * i by omega]
  rfl

/-- Eight bytes that are a value's `byteOf`s hold it. -/
theorem wordAt_byteOf {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) : WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi ↦ by
    rw [h i hi, Sym.byteOf, Nat.pow_mul]

/-- A `K`'s eight bytes from `a` hold its word. -/
theorem wordAt_kBytes {d : DataMem} {a : BitVec 64} {v : LeanVM.Parameters.K}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = (LeanVM.Parameters.K.toBytes v)[i]?) :
    WordAt d a 8 (kWord v).toNat :=
  wordAt_byteOf fun i hi ↦ by
    rw [h i hi, LeanVM.Parameters.K.toBytes, wordBytes_byteOf, List.getElem?_map,
      List.getElem?_range hi]
    rfl

/-! ## Memory at a cut -/

section
variable [Kraken.Labels] {x : Ctx}

/-- A word of a read region is as at the entry in memory changed only where the claim may change it. -/
theorem Ok.word_in (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod)
    {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) {o n v : Nat}
    (hn : o + n ≤ N) (hw : WordAt x.m0.dmem (a + BitVec.ofNat 64 o) n v) :
    WordAt d (a + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have := hs _ (hx.read ha (i := o + i) (by omega)).2.2.1
    rwa [← addr_add] at this

/-- A byte of a read region is as at the entry in memory changed only where the claim may change it. -/
theorem Ok.byte_in (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod)
    {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) {i : Nat} (hi : i < N) :
    d.get? (a + BitVec.ofNat 64 i) = x.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  hs _ (hx.read ha hi).2.2.1

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The frame's region at a cut whose region `0` is the frame. -/
theorem frame_region {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 480 x.Out H A P g st) :
    (A.envAt k g st.data).regions[0]? = some (x.fr, 488) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0]
  simp only [Option.map_some, hA.fixed.base_eq]
  rfl

/-- **Memory at a cut** whose dirty range is the frame's `480` bytes: the entry's but on the claim's
stack, in the columns, and where the entry had no data memory. -/
theorem Ok.same (hx : Ok x) {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) (hd : A.dirty = [(0, 0, 480)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 480 x.Out (fun _ _ ↦ False) A P g st) :
    SameOutside x.m0.dmem st.data.dmem (fun p ↦ x.Mod p ∨ Unm x.m0 p) := by
  refine hA.frame.mono fun p h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hd, List.mem_singleton] at hq
    subst hq
    rw [frame_region h0 hA] at hb
    cases hb
    have hf := hx.fr_toNat
    have := hx.rsp
    have := hx.big
    exact .inl (.inl (hx.scratch_iff.mpr (by simp only at h1 h2; omega)))
  · exact h.elim
  · rcases h with h | h
    · exact .inl (.inr h)
    · rw [hx.below_iff] at h
      exact .inl (.inl (hx.scratch_iff.mpr (by have := hx.big; omega)))
  · exact .inr h

/-- A read byte, data memory at the entry, is as at the entry at a cut. -/
theorem Ok.read_at (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d (fun p ↦ x.Mod p ∨ Unm x.m0 p))
    {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) {i : Nat} (hi : i < N)
    (hm : (x.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    d.get? (a + BitVec.ofNat 64 i) = x.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  hs _ fun h ↦ h.elim (hx.read ha hi).2.2.1 fun h ↦ by
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A word of a read region, as at the entry, at a cut. -/
theorem Ok.word_at (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d (fun p ↦ x.Mod p ∨ Unm x.m0 p))
    {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) {o n v : Nat}
    (hn : o + n ≤ N) (hw : WordAt x.m0.dmem (a + BitVec.ofNat 64 o) n v) :
    WordAt d (a + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have := hx.read_at hs ha (i := o + i) (by omega) (by rw [← addr_add]; exact hw.1 i hi)
    rwa [← addr_add] at this

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
