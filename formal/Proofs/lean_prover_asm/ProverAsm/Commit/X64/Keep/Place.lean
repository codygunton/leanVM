module

public import ProverAsm.Commit.X64.Absorb.ABuilder
public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Keep.SinkSteps
public import ProverAsm.Contract.Commit.MerkleComposes
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Contract.Commit.MerklePre
public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.MerkleInst.Foot

/-!
# The place of a Merkle sink

Two functions hand a Merkle sink to the transform: `commit_keeping` and the recursive prover's commitment of a level's next word. Both sinks are the same closure: its environment's word is the address of a
`MerkleBuilder`, on which it calls `absorb`. The two differ in where the builder and the environment are, in the vtable, in the leaf hasher and in the rows.

- `Place`: where the sink's memory is, and the shape of the tree and of the rows. The modules on the sink's job (`Keep/Claim*`, `Keep/Pub*`, `Keep/Run*`, `Keep/Lone*`, `Keep/Sink*`) take a place.
- `Place.Ok`: what they use of it. `Place.Image`: the read-only data of the sink's code. `Place.CtxOk`: the model's context is of this tree and these rows.
- `keepPlace` (`Keep/KeepPlace.lean`) is `commit_keeping`'s place, `recPlace` (`Whir/Rec/Commit/SinkPlace.lean`) the recursive prover's.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Contract.Commit (dispatchRo)
open LeanVM.Semantics

@[expose] public section

/-- **The place of a Merkle sink**: the builder is at `hdr`, its nodes at `np`, its box of slices at `up` and level `j`'s counters at `ups[j]`; the closure's environment is at `env`, its vtable at `vt`.

- The tree has `2^N` leaves, hashed by `lh`, and is cut at level `cut`.
- The transform has `T` threads. It works in `2^b` windows and gives the sink blocks of `2^k` rows of `rw` words, from the layer `rate`; `lane` gives the lanes of the message.
- `Arena`: the bytes where the flags' block may be. `Free`: the threads' scratch cells. `d0`: a memory with the read-only bytes of the sink's code. -/
structure Place where
  hdr : BitVec 64
  env : BitVec 64
  vt : BitVec 64
  np : BitVec 64
  up : BitVec 64
  ups : List (BitVec 64)
  N : Nat
  cut : Nat
  lh : LeafHasher
  T : Nat
  b : Nat
  k : Nat
  rw : Nat
  rate : Nat
  lane : Nat → Array K
  Arena : BitVec 64 → Prop
  Free : BitVec 64 → Prop
  d0 : DataMem

/-- A runtime state for an argument that nothing reads. -/
def anyRt : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

namespace Place

/-- The address of level `j`'s counters. -/
abbrev uptr (P : Place) : Nat → BitVec 64 := fun j => P.ups.getD j 0

/-- The closure. -/
def sink [Kraken.Labels] (P : Place) : Sink := ⟨P.env, P.vt, Kraken.label! Sink.closureLabel⟩

/-- The rows of a window. -/
abbrev winRows (P : Place) : Nat := 2 ^ (P.N - P.b)

/-- The first row of the window `w`; the windows go from the last. -/
abbrev firstRow (P : Place) (w : Nat) : Nat := 2 ^ (P.N - P.b) * (w - 1)

/-- The finished rows of the block from a row. -/
def blk (P : Place) : Nat → List K := blockRows P.N P.rate P.rw P.k P.lane

/-- **What the sink's proofs use of a place.**

- `layout`, `inv`: the builder's header, nodes and counters are laid out as the model's steps need, apart from the flags' bytes and the scratch cells, and some memory meets the sink's invariant.
- `upsLen`, `upsAligned`: one box of counters for each level, aligned.
- `T1`, `kb`, `words`, `rw8`, `small`: there is a thread, the blocks fit the windows, and the rows of a block fit memory.
- `leaf`, `rowBytes`: the leaf hasher is one `absorb` takes, and a row has `rw` words.
- `envWrap`, `envHdr`, `aligned`: the environment's word does not wrap around and is off the builder's header, which is aligned.
- `ro`: the builder's bytes and the flags' are off the read-only bytes of a dispatch. -/
structure Ok [Host] (P : Place) : Prop where
  layout : Layout P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena P.Free
  inv : ∃ d, MerkleInv P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut P.lh [] P.Arena P.Free d
  upsLen : P.ups.length = Nat.log2 (2 ^ P.N) + 1
  upsAligned : ∀ u ∈ P.ups, u.toNat % 8 = 0
  T1 : 1 ≤ P.T
  kb : P.k + P.b ≤ P.N
  words : 8 * (2 ^ P.k * P.rw) < 2 ^ 63
  rw8 : 8 ≤ P.rw
  small : P.N ≤ 57
  leaf : LeafOk P.lh
  rowBytes : P.lh.rowBytes = 8 * P.rw
  envWrap : NoWrap P.env 8
  envHdr : Apart P.env 8 P.hdr 328
  aligned : P.hdr.toNat % 8 = 0
  ro : ∀ q, merkleJ P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut [] q ∨ P.Arena q → ¬ dispatchRo P.T q

/-- **The model's context `cx` is the place's**: the same tree, blocks and leaf hasher, the batch width `lanes`, and its rows are those the transform gives. -/
structure CtxOk (P : Place) (cx : Ctx) (lanes : Nat) : Prop where
  hh : cx.sh.h = P.N
  hb : cx.sh.b = P.k
  hc : cx.sh.c = P.cut
  hl : cx.sh.lanes = lanes
  hπ : cx.π = keccakF1600
  hlh : cx.lh = P.lh
  hrows : ∀ t < 2 ^ (P.N - P.k), ProverAsm.Contract.Commit.Merkle.rowsOf (8 * P.rw) (P.blk (t * 2 ^ P.k)) = cx.rows t

variable {P : Place}

/-- `CtxOk` at a place given by its fields. -/
theorem CtxOk.of_fields {cx : Ctx} {lanes N T b k rw rate cut : Nat} {hdr env vt np up : BitVec 64} {ups : List (BitVec 64)} {lh : LeafHasher} {lane : Nat → Array K} {Arena Free : BitVec 64 → Prop} {d0 : DataMem}
    (hh : cx.sh.h = N) (hb : cx.sh.b = k) (hc : cx.sh.c = cut) (hl : cx.sh.lanes = lanes) (hπ : cx.π = keccakF1600) (hlh : cx.lh = lh)
    (hrows : ∀ t < 2 ^ (N - k), ProverAsm.Contract.Commit.Merkle.rowsOf (8 * rw) (blockRows N rate rw k lane (t * 2 ^ k)) = cx.rows t) :
    (Place.mk hdr env vt np up ups N cut lh T b k rw rate lane Arena Free d0).CtxOk cx lanes :=
  ⟨hh, hb, hc, hl, hπ, hlh, hrows⟩

/-- `Ok` at a place given by its fields, from `Ok` at every block size `k'` with the two bounds. The commit's block size is a `def` that Lean should not evaluate. -/
theorem Ok.of_all [Host] {N T b k rw rate cut : Nat} {hdr env vt np up : BitVec 64} {ups : List (BitVec 64)} {lh : LeafHasher} {lane : Nat → Array K} {Arena Free : BitVec 64 → Prop} {d0 : DataMem}
    (kb : k + b ≤ N) (words : 8 * (2 ^ k * rw) < 2 ^ 63) (H : ∀ k', k' + b ≤ N → 8 * (2 ^ k' * rw) < 2 ^ 63 → (Place.mk hdr env vt np up ups N cut lh T b k' rw rate lane Arena Free d0).Ok) :
    (Place.mk hdr env vt np up ups N cut lh T b k rw rate lane Arena Free d0).Ok := H k kb words

/-- The header does not wrap around. -/
theorem Ok.hdrWrap [Host] (h : P.Ok) : NoWrap P.hdr 328 :=
  let ⟨_, hI⟩ := h.inv
  hI.2.2.2.2.1 _ List.mem_cons_self

/-- The `Once` word does not wrap around. -/
theorem Ok.onceWrap [Host] (h : P.Ok) : NoWrap (off P.hdr 304) 4 := by
  have h1 := h.hdrWrap
  unfold NoWrap at h1 ⊢
  simp only [off]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The environment's word is off the builder's header. -/
theorem Ok.env_off [Host] (h : P.Ok) {q : BitVec 64} (hq : InRange P.env 8 q) : ¬ InRange P.hdr 328 q :=
  ProverAsm.Runtime.not_inRange_both h.envHdr h.envWrap h.hdrWrap hq

/-- The nodes and counters are off the scratch cells. -/
theorem Ok.free [Host] (h : P.Ok) : ∀ q, InBuilder P.np P.uptr (2 ^ P.N) P.cut q → ¬ P.Free q := fun q hq =>
  let ⟨_, hI⟩ := h.inv
  (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1

/-- Level `j`'s counters are at `ups[j]`. -/
theorem uptr_eq (j : Nat) (hj : j < P.ups.length) : P.uptr j = P.ups[j] := by
  simp [uptr, List.getD_eq_getElem?_getD, hj]

/-- The counters' boxes are as many as the levels, `P.uptr j` level `j`'s. -/
theorem Ok.ups [Host] (h : P.Ok) : P.ups.length = Nat.log2 (2 ^ P.N) + 1 ∧ ∀ j (hj : j < P.ups.length), P.uptr j = P.ups[j] :=
  ⟨h.upsLen, uptr_eq⟩

/-- A row has a word. -/
theorem Ok.rw0 [Host] (h : P.Ok) : 0 < P.rw := Nat.lt_of_lt_of_le (by decide) h.rw8

end Place

/-! ## Memory facts -/

/-- The `n` bytes at `a + o` are among the `m` bytes at `a` when `o + n ≤ m`. -/
theorem inRange_of_add {a q : BitVec 64} {o n m : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (hm : o + n ≤ m)
    (hm64 : m < 2 ^ 64) : InRange a m q := by
  simp only [InRange] at h ⊢
  have := a.isLt; have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The header words a claim writes are bytes of the builder's slot. -/
theorem hdrW_slot {p q : BitVec 64} (h : MerkleInst.HdrW p q) : InRange p 328 q := by
  rcases h with h | h
  · exact inRange_of_add (o := mbFlagsPtr) h (by decide) (by decide)
  · exact inRange_of_add (o := mbFlagsLen) h (by decide) (by decide)

section
variable {d d' : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat} {st : Builder}
  {fp : Option (BitVec 64 × Nat)}

/-- The nodes `st` holds, from the cut up, are in a memory that agrees on the nodes' buffer. -/
theorem nodes_agree (hB : BuilderAt d p lanes st np up ups fp)
    (ha : ∀ a, InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) a → d'.get? a = d.get? a) :
    ∀ j i v, st.cut ≤ j → j ≤ Nat.log2 st.numLeaves → i < st.width j → st.nodes j i = some v →
      BytesAt d' (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)))
        (LeanVM.Protocol.KeccakHash.digestBytes v) := by
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, -, -, hnw, -, hnodes, -⟩ := hB
  intro j i v hcj hjl hiw hv t ht
  rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht
  have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
  have hsl := ProverAsm.Commit.X64.Absorb.slot_lt (k := K) (c := st.cut) hcj hjK
    (by simp only [Builder.width, hK] at hiw; exact hiw)
  rw [← hK] at hsl
  unfold NoWrap at hnw
  rw [← hnodes j i v hcj hjl hiw hv t (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact ht)]
  refine ha _ ?_
  simp only [off]
  rw [addr_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

end

theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at *
  omega

/-- Bytes from a byte list are data memory. -/
theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

theorem length_toBytes (x : K) : x.toBytes.length = 8 := by
  simpa using ProverAsm.Contract.Commit.length_flatMap_toBytes [x]

end

end ProverAsm.Commit.X64.Keep
